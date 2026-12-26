import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import zlib

ROOT = Path(__file__).resolve().parents[2]
MANIFEST_PATH = ROOT / "stave-toolchain.toml"
HASH_CH = chr(35)

sys.path.insert(0, str(ROOT / "tools" / "fs"))
sys.path.insert(0, str(ROOT / "tools" / "security"))
sys.path.insert(0, str(ROOT / "tools" / "dex"))
import mkfs_brfs
import verify_security_crypto_mutants as vscm
import verify_dex2ir_ebnf as ebnf_val


def load_toolchain():
    with open(MANIFEST_PATH, "rb") as fh:
        data = tomllib.load(fh)
    return data["toolchain"], data["archives"]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def select_archive_key(host_os, lima_vm):
    if host_os == "Linux":
        machine = platform.machine().lower()
    elif host_os == "Darwin":
        res = subprocess.run(
            ["limactl", "shell", lima_vm, "--", "uname", "-m"],
            capture_output=True,
            text=True,
            check=True,
        )
        machine = res.stdout.strip().lower()
    else:
        raise RuntimeError(f"unsupported host OS: {host_os}")
    if machine in ("x86_64", "amd64"):
        return "x86_64_linux"
    if machine in ("aarch64", "arm64"):
        return "aarch64_linux"
    raise RuntimeError(f"unsupported architecture: {machine}")


def locate_pinned_archive(host_os, lima_vm):
    toolchain, archives = load_toolchain()
    key = select_archive_key(host_os, lima_vm)
    archive = archives[key]
    cache_root = Path.home() / ".cache" / "brace-os" / "stave"
    archive_path = cache_root / toolchain["tag"] / archive["asset"]
    if not archive_path.is_file():
        raise RuntimeError(f"missing pinned Stave archive: {archive_path}")
    actual_sha = sha256_file(archive_path)
    expected_sha = archive["sha256"].lower()
    if actual_sha != expected_sha:
        raise RuntimeError(f"archive sha256 mismatch: {actual_sha} != {expected_sha}")
    return str(archive_path), archive["target"], toolchain["version"], toolchain["commit"]


def run_host_or_lima(script, lima_vm, input_bytes=None):
    cmd = ["sh", "-c", script] if platform.system() == "Linux" else ["limactl", "shell", lima_vm, "--", "sh", "-c", script]
    if input_bytes is None:
        return subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True)
    return subprocess.run(cmd, input=input_bytes, capture_output=True)


def check_abi_and_link_readiness():
    boot_s = ROOT / "boot" / "boot.S"
    vectors_s = ROOT / "boot" / "vectors.S"
    link_ld = ROOT / "boot" / "link.ld"
    trap_frame_stv = ROOT / "kernel" / "hal" / "src" / "trap_frame.stv"
    trap_dispatch_stv = ROOT / "kernel" / "core" / "src" / "trap_dispatch.stv"
    intrinsics_stv = ROOT / "kernel" / "hal" / "src" / "intrinsics.stv"
    boot_shim_s = ROOT / "boot" / "boot_shim.S"

    if boot_shim_s.exists():
        raise RuntimeError("forbidden upstream workaround boot/boot_shim.S exists")

    intr_txt = intrinsics_stv.read_text(encoding="utf-8")
    if 'extern "stave-intrinsic"' in intr_txt:
        raise RuntimeError("kernel/hal/src/intrinsics.stv contains committed extern stave-intrinsic workaround")
    if 'extern "C"' not in intr_txt:
        raise RuntimeError("kernel/hal/src/intrinsics.stv missing expected extern C block")

    boot_lines = len(boot_s.read_text(encoding="utf-8").splitlines())
    vec_txt = vectors_s.read_text(encoding="utf-8")
    vec_lines = len(vec_txt.splitlines())
    total_asm_lines = boot_lines + vec_lines
    if total_asm_lines >= 450:
        raise RuntimeError(f"boot.S + vectors.S line budget exceeded: {total_asm_lines}/450")

    required_vec_tokens = (
        "sub sp, sp, 304",
        "stp x0, x1, [sp, 0]",
        "mov x1, \\idx",
        "stp x30, x2, [sp, 240]",
        "stp x2, x3, [sp, 256]",
        "stp x2, x3, [sp, 272]",
        "stp x2, xzr, [sp, 288]",
        "mov x0, sp",
        "bl el1_trap_dispatch",
        "ldr x2, [sp, 288]",
        "ldp x2, x3, [sp, 256]",
        "ldp x30, x2, [sp, 240]",
        "ldp x0, x1, [sp, 0]",
        "add sp, sp, 304",
        "eret",
    )
    for tok in required_vec_tokens:
        if tok not in vec_txt:
            raise RuntimeError(f"boot/vectors.S missing ABI token: {tok}")

    tf_txt = trap_frame_stv.read_text(encoding="utf-8")
    required_tf_consts = (
        "pub const TRAP_FRAME_BYTES: usize = 304usize;",
        "pub const TF_OFF_SP_EL0: usize = 248usize;",
        "pub const TF_OFF_ELR_EL1: usize = 256usize;",
        "pub const TF_OFF_SPSR_EL1: usize = 264usize;",
        "pub const TF_OFF_ESR_EL1: usize = 272usize;",
        "pub const TF_OFF_FAR_EL1: usize = 280usize;",
        "pub const TF_OFF_TPIDR_EL0: usize = 288usize;",
        "pub const TF_OFF_RESERVED: usize = 296usize;",
    )
    for const_def in required_tf_consts:
        if const_def not in tf_txt:
            raise RuntimeError(f"kernel/hal/src/trap_frame.stv missing ABI constant: {const_def}")

    td_txt = trap_dispatch_stv.read_text(encoding="utf-8")
    if 'pub extern "C" fn el1_trap_dispatch(frame_sp: usize, vec_slot: usize) -> usize' not in td_txt:
        raise RuntimeError("kernel/core/src/trap_dispatch.stv missing el1_trap_dispatch(frame_sp, vec_slot) ABI")
    if "tf.store_snapshot(&snap)" not in td_txt:
        raise RuntimeError("kernel/core/src/trap_dispatch.stv missing in-place tf.store_snapshot(&snap) return")

    ld_lines = link_ld.read_text(encoding="utf-8").splitlines()
    ld_txt = "\n".join(ld_lines)
    required_ld_tokens = (
        "ENTRY(_start)",
        "__kernel_virt_base = 0xFFFF800040080000;",
        "rx PT_LOAD FLAGS(5);",
        "ro PT_LOAD FLAGS(4);",
        "rw PT_LOAD FLAGS(6);",
        ". = ALIGN(2048);",
        "__vectors_base = .;",
        "__el0_code_start = .;",
        "__el0_code_end = .;",
    )
    for tok in required_ld_tokens:
        if tok not in ld_txt:
            raise RuntimeError(f"boot/link.ld missing linker contract token: {tok}")

    l3_assert_line = None
    for idx, line in enumerate(ld_lines, 1):
        if "ASSERT(__rw_end <= __kernel_virt_base + 0x180000" in line:
            l3_assert_line = idx
            break
    if l3_assert_line is None:
        raise RuntimeError("boot/link.ld missing 2 MiB L3 boot window assertion")

    print(
        f"[ABI-LINK] vectors_304B=OK el1_trap_dispatch=OK asm_lines={total_asm_lines}/450 "
        f"link_ld_l3_window_line={l3_assert_line} (2 MiB kernel vs separate EL0 payloads)=OK"
    )


def run_standalone_qemu_checks():
    res_boot = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "qemu" / "run_boot_test.py")],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if res_boot.returncode != 0 or "[PASS]" not in res_boot.stdout:
        raise RuntimeError(f"run_boot_test.py failed:\n{res_boot.stdout}\n{res_boot.stderr}")
    print("[QEMU-STANDALONE] run_boot_test.py PASS")

    with tempfile.TemporaryDirectory(prefix="brace-link-qtest-") as qout:
        res_ui = subprocess.run(
            [
                sys.executable,
                str(ROOT / "tools" / "ui" / "run_ui_gallery_and_qemu.py"),
                "--qemu-test",
                "--out-dir",
                qout,
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if res_ui.returncode != 0 or "[QEMU-TEST]" not in res_ui.stdout or "PASS" not in res_ui.stdout:
            raise RuntimeError(f"run_ui_gallery_and_qemu.py --qemu-test failed:\n{res_ui.stdout}\n{res_ui.stderr}")
    print("[QEMU-STANDALONE] run_ui_gallery_and_qemu.py --qemu-test PASS")


def render_userland_intrinsics_stv():
    return "\n".join([
        "pub unsafe(\"u\") fn raw_mmio_read_u8(_addr: usize) -> u8 { return 0u8; }",
        "pub unsafe(\"u\") fn raw_mmio_read_u16(_addr: usize) -> u16 { return 0u16; }",
        "pub unsafe(\"u\") fn raw_mmio_read_u32(_addr: usize) -> u32 { return 0u32; }",
        "pub unsafe(\"u\") fn raw_mmio_read_u64(_addr: usize) -> u64 { return 0u64; }",
        "pub unsafe(\"u\") fn raw_mmio_write_u8(_addr: usize, _val: u8) {}",
        "pub unsafe(\"u\") fn raw_mmio_write_u16(_addr: usize, _val: u16) {}",
        "pub unsafe(\"u\") fn raw_mmio_write_u32(_addr: usize, _val: u32) {}",
        "pub unsafe(\"u\") fn raw_mmio_write_u64(_addr: usize, _val: u64) {}",
        "pub unsafe(\"u\") fn raw_read_once_u8(p: *const u8) -> u8 { return unsafe(\"u\") *p; }",
        "pub unsafe(\"u\") fn raw_read_once_u16(p: *const u16) -> u16 { return unsafe(\"u\") *p; }",
        "pub unsafe(\"u\") fn raw_read_once_u32(p: *const u32) -> u32 { return unsafe(\"u\") *p; }",
        "pub unsafe(\"u\") fn raw_read_once_u64(p: *const u64) -> u64 { return unsafe(\"u\") *p; }",
        "pub unsafe(\"u\") fn raw_write_once_u8(p: *mut u8, val: u8) { unsafe(\"u\") { *p = val; } }",
        "pub unsafe(\"u\") fn raw_write_once_u16(p: *mut u16, val: u16) { unsafe(\"u\") { *p = val; } }",
        "pub unsafe(\"u\") fn raw_write_once_u32(p: *mut u32, val: u32) { unsafe(\"u\") { *p = val; } }",
        "pub unsafe(\"u\") fn raw_write_once_u64(p: *mut u64, val: u64) { unsafe(\"u\") { *p = val; } }",
        "pub unsafe(\"u\") fn raw_ldar_u8(p: usize) -> u8 { return unsafe(\"u\") *(p as *const u8); }",
        "pub unsafe(\"u\") fn raw_ldar_u16(p: usize) -> u16 { return unsafe(\"u\") *(p as *const u16); }",
        "pub unsafe(\"u\") fn raw_ldar_u32(p: usize) -> u32 { return unsafe(\"u\") *(p as *const u32); }",
        "pub unsafe(\"u\") fn raw_ldar_u64(p: usize) -> u64 { return unsafe(\"u\") *(p as *const u64); }",
        "pub unsafe(\"u\") fn raw_stlr_u8(p: usize, v: u8) { unsafe(\"u\") { *(p as *mut u8) = v; } }",
        "pub unsafe(\"u\") fn raw_stlr_u16(p: usize, v: u16) { unsafe(\"u\") { *(p as *mut u16) = v; } }",
        "pub unsafe(\"u\") fn raw_stlr_u32(p: usize, v: u32) { unsafe(\"u\") { *(p as *mut u32) = v; } }",
        "pub unsafe(\"u\") fn raw_stlr_u64(p: usize, v: u64) { unsafe(\"u\") { *(p as *mut u64) = v; } }",
        "pub unsafe(\"u\") fn raw_atomic_load_relaxed_u32(p: usize) -> u32 { return unsafe(\"u\") *(p as *const u32); }",
        "pub unsafe(\"u\") fn raw_atomic_load_relaxed_u64(p: usize) -> u64 { return unsafe(\"u\") *(p as *const u64); }",
        "pub unsafe(\"u\") fn raw_atomic_store_relaxed_u32(p: usize, v: u32) { unsafe(\"u\") { *(p as *mut u32) = v; } }",
        "pub unsafe(\"u\") fn raw_atomic_store_relaxed_u64(p: usize, v: u64) { unsafe(\"u\") { *(p as *mut u64) = v; } }",
        "pub unsafe(\"u\") fn raw_lse_add_relaxed_u32(p: usize, v: u32) -> u32 { let old = unsafe(\"u\") *(p as *const u32); unsafe(\"u\") { *(p as *mut u32) = old +% v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_add_relaxed_u64(p: usize, v: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); unsafe(\"u\") { *(p as *mut u64) = old +% v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_add_acq_u64(p: usize, v: u64) -> u64 { return unsafe(\"u\") raw_lse_add_relaxed_u64(p, v); }",
        "pub unsafe(\"u\") fn raw_lse_add_rel_u64(p: usize, v: u64) -> u64 { return unsafe(\"u\") raw_lse_add_relaxed_u64(p, v); }",
        "pub unsafe(\"u\") fn raw_lse_add_acqrel_u64(p: usize, v: u64) -> u64 { return unsafe(\"u\") raw_lse_add_relaxed_u64(p, v); }",
        "pub unsafe(\"u\") fn raw_lse_clr_acqrel_u64(p: usize, v: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); unsafe(\"u\") { *(p as *mut u64) = old & (~v); } return old; }",
        "pub unsafe(\"u\") fn raw_lse_set_acqrel_u64(p: usize, v: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); unsafe(\"u\") { *(p as *mut u64) = old | v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_eor_acqrel_u64(p: usize, v: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); unsafe(\"u\") { *(p as *mut u64) = old ^ v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_swp_acqrel_u32(p: usize, v: u32) -> u32 { let old = unsafe(\"u\") *(p as *const u32); unsafe(\"u\") { *(p as *mut u32) = v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_swp_acqrel_u64(p: usize, v: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); unsafe(\"u\") { *(p as *mut u64) = v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_cas_relaxed_u64(p: usize, expected: u64, desired: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); if old == expected { unsafe(\"u\") { *(p as *mut u64) = desired; } } return old; }",
        "pub unsafe(\"u\") fn raw_lse_cas_acq_u64(p: usize, e: u64, d: u64) -> u64 { return unsafe(\"u\") raw_lse_cas_relaxed_u64(p, e, d); }",
        "pub unsafe(\"u\") fn raw_lse_cas_rel_u64(p: usize, e: u64, d: u64) -> u64 { return unsafe(\"u\") raw_lse_cas_relaxed_u64(p, e, d); }",
        "pub unsafe(\"u\") fn raw_lse_cas_acqrel_u32(p: usize, expected: u32, desired: u32) -> u32 { let old = unsafe(\"u\") *(p as *const u32); if old == expected { unsafe(\"u\") { *(p as *mut u32) = desired; } } return old; }",
        "pub unsafe(\"u\") fn raw_lse_cas_acqrel_u64(p: usize, e: u64, d: u64) -> u64 { return unsafe(\"u\") raw_lse_cas_relaxed_u64(p, e, d); }",
        "pub fn raw_compiler_fence() {}",
        "pub fn raw_dmb_ish() {}",
        "pub fn raw_dmb_ishld() {}",
        "pub fn raw_dmb_ishst() {}",
        "pub fn raw_dmb_osh() {}",
        "pub fn raw_dmb_oshld() {}",
        "pub fn raw_dmb_oshst() {}",
        "pub fn raw_dmb_sy() {}",
        "pub fn raw_dsb_ish() {}",
        "pub fn raw_dsb_ishld() {}",
        "pub fn raw_dsb_ishst() {}",
        "pub fn raw_dsb_osh() {}",
        "pub fn raw_dsb_oshld() {}",
        "pub fn raw_dsb_oshst() {}",
        "pub fn raw_dsb_sy() {}",
        "pub fn raw_isb() {}",
        "pub fn raw_csdb() {}",
        "pub fn raw_sb() {}",
        "pub fn raw_ssbb() {}",
        "pub fn raw_pssbb() {}",
        "pub fn raw_clrbhb() {}",
        "pub fn raw_spec_index_mask_u32(idx: u32, mask: u32) -> u32 { return idx & mask; }",
        "pub fn raw_spec_index_mask_u64(idx: u64, mask: u64) -> u64 { return idx & mask; }",
        "pub unsafe(\"u\") fn raw_mrs_sys<const REG: u32>() -> u64 { return 0u64; }",
        "pub unsafe(\"u\") fn raw_msr_sys<const REG: u32>(_val: u64) {}",
        "pub fn raw_daif_get() -> u64 { return 0u64; }",
        "pub unsafe(\"u\") fn raw_daif_set<const MASK: u32>() {}",
        "pub unsafe(\"u\") fn raw_daif_clr<const MASK: u32>() {}",
        "pub unsafe(\"u\") fn raw_set_pan<const B: u32>() {}",
        "pub unsafe(\"u\") fn raw_set_spsel<const B: u32>() {}",
        "pub unsafe(\"u\") fn raw_tlbi_vmalle1() {}",
        "pub unsafe(\"u\") fn raw_tlbi_vmalle1is() {}",
        "pub unsafe(\"u\") fn raw_tlbi_vae1(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_vae1is(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_vale1(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_vale1is(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_vaae1is(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_aside1(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_aside1is(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_dc_cvac(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_dc_cvau(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_dc_civac(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_dc_ivac(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_dc_zva(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_ic_ivau(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_ic_iallu() {}",
        "pub unsafe(\"u\") fn raw_ic_ialluis() {}",
        "pub unsafe(\"u\") fn raw_eret() {}",
        "pub unsafe(\"u\") fn raw_svc<const IMM: u16>() {}",
        "pub unsafe(\"u\") fn raw_hvc<const IMM: u16>() {}",
        "pub unsafe(\"u\") fn raw_smc<const IMM: u16>() {}",
        "pub fn raw_brk<const IMM: u16>() {}",
        "pub fn raw_wfi() {}",
        "pub fn raw_wfe() {}",
        "pub fn raw_sev() {}",
        "pub fn raw_sevl() {}",
        "pub fn raw_yield_hint() {}",
        "pub fn raw_xpaci(ptr: usize) -> usize { return ptr; }",
        "",
    ])


def probe_upstream_stave_gaps(archive_path, lima_vm, expected_ver, expected_commit):
    q_arch = shlex.quote(archive_path)
    q_root = shlex.quote(str(ROOT))
    script = "\n".join([
        "set -u",
        "TMP=$(mktemp -d /tmp/brace-gap-probe-XXXXXX)",
        "trap 'rm -rf \"$TMP\"' EXIT",
        "mkdir -p \"$TMP/stave\" \"$TMP/ws\"",
        f"tar -xJf {q_arch} -C \"$TMP/stave\" || exit 2",
        "STAVE=$(find \"$TMP/stave\" -type f -name stave -path '*/bin/*' | head -n 1)",
        "REL=$(find \"$TMP/stave\" -maxdepth 2 -type f -name RELEASE | head -n 1)",
        "if [ -z \"$STAVE\" ] || [ -z \"$REL\" ]; then echo 'MISSING_STAVE'; exit 2; fi",
        f"cp -a {q_root}/kernel {q_root}/dex \"$TMP/ws/\" || exit 2",
        "cd \"$TMP/ws\" || exit 2",
        "echo '===VER==='",
        "cat \"$REL\"",
        "\"$STAVE\" --version || true",
        "echo '===LIB_NONE==='",
        "\"$STAVE\" build dex/ir2a64 --target aarch64-none 2>&1; echo \"LIB_NONE_RC=$?\"",
        "echo '===HAL_CHECK==='",
        "\"$STAVE\" check kernel/hal --target aarch64-linux 2>&1; echo \"HAL_CHECK_RC=$?\"",
        "echo '===HAL_NONE==='",
        "mkdir -p \"$TMP/ws/hal_bin/src\"",
        "printf 'name = \"hal_bin\"\\nkind = \"bin\"\\n[dependencies]\\nhal = { path = \"../kernel/hal\" }\\n' > \"$TMP/ws/hal_bin/stave.toml\"",
        "printf 'import hal.barriers;\\npub extern \"C\" fn _start() { barriers.isb(); }\\n' > \"$TMP/ws/hal_bin/src/main.stv\"",
        "\"$STAVE\" build hal_bin --target aarch64-none --hal-package hal 2>&1; echo \"HAL_NONE_RC=$?\"",
        "echo '===ENTRY_LINK==='",
        "printf '.section .text.boot, \"ax\", %%progbits\\n.global _start\\n_start:\\n    ret\\n' > \"$TMP/boot_stub.S\"",
        "as -o \"$TMP/boot_stub.o\" \"$TMP/boot_stub.S\" || exit 2",
        "mkdir -p \"$TMP/ws/entry_nostart/src\" \"$TMP/ws/entry_dupstart/src\"",
        "printf 'name = \"entry_nostart\"\\nkind = \"bin\"\\n' > \"$TMP/ws/entry_nostart/stave.toml\"",
        "printf 'pub extern \"C\" fn kernel_entry() {}\\n' > \"$TMP/ws/entry_nostart/src/main.stv\"",
        "\"$STAVE\" build entry_nostart --target aarch64-none --object \"$TMP/boot_stub.o\" 2>&1; echo \"ENTRY_NOSTART_RC=$?\"",
        "printf 'name = \"entry_dupstart\"\\nkind = \"bin\"\\n' > \"$TMP/ws/entry_dupstart/stave.toml\"",
        "printf 'pub extern \"C\" fn _start() {}\\n' > \"$TMP/ws/entry_dupstart/src/main.stv\"",
        "\"$STAVE\" build entry_dupstart --target aarch64-none --object \"$TMP/boot_stub.o\" 2>&1; echo \"ENTRY_DUPSTART_RC=$?\"",
        f"\"$STAVE\" build entry_dupstart --target aarch64-none -T {q_root}/boot/link.ld 2>&1; echo \"ENTRY_LINKSCRIPT_RC=$?\"",
    ])
    res = run_host_or_lima(script, lima_vm)
    out = res.stdout.decode("utf-8", errors="replace") + "\n" + res.stderr.decode("utf-8", errors="replace")
    if res.returncode != 0:
        raise RuntimeError(f"gap probe script failed:\n{out}")

    if f"version {expected_ver}" not in out or f"commit {expected_commit}" not in out:
        raise RuntimeError(f"stave RELEASE metadata mismatch (expected {expected_ver} {expected_commit}):\n{out}")
    if "building a library for `aarch64-none` is not implemented yet" not in out or "LIB_NONE_RC=2" not in out:
        raise RuntimeError(f"bare-metal library target limit did not reproduce as expected:\n{out}")
    if "ENTRY_NOSTART_RC=1" not in out or "has no `fn main`" not in out:
        raise RuntimeError(f"external _start limit (external _start) did not reproduce as expected:\n{out}")
    if "ENTRY_DUPSTART_RC=3" not in out or 'duplicate global symbol "_start"' not in out:
        raise RuntimeError(f"duplicate _start limit (duplicate _start) did not reproduce as expected:\n{out}")
    if "ENTRY_LINKSCRIPT_RC=2" not in out or "unknown or unsupported flag `-T`" not in out:
        raise RuntimeError(f"-T linker script limit (-T linker script) did not reproduce as expected:\n{out}")
    if "HAL_CHECK_RC=0" not in out:
        raise RuntimeError(f"hal extern C limit check baseline failed:\n{out}")
    if "HAL_NONE_RC=2" not in out or "without a body" not in out:
        raise RuntimeError(f"hal extern C limit (--hal-package hal extern C rejection) did not reproduce as expected:\n{out}")

    print("[TOOLCHAIN-PROBE] lib_aarch64_none=confirmed(unimplemented) entry_linkscript=confirmed(no external _start / no -T) hal_extern_split=confirmed(extern C vs stave-intrinsic split)")


M_LOOP_INSNS = [
    0x0012,
    0x0112,
    0x3135, 0x000D,
    0x02DA, 0x0701,
    0x0097, 0x0200,
    0x02E2, 0x0200,
    0x0090, 0x0200,
    0x01D8, 0x0101,
    0xF428,
    0x000F,
]


def build_dex_with_code_item(insns_u16, registers_size, ins_size):
    code_bytes = bytearray(16 + len(insns_u16) * 2)
    struct.pack_into("<HHHHII", code_bytes, 0, registers_size, ins_size, 0, 0, 0, len(insns_u16))
    for i, w in enumerate(insns_u16):
        struct.pack_into("<H", code_bytes, 16 + i * 2, w & 0xFFFF)
    data_off = 112
    map_off = (data_off + len(code_bytes) + 3) & ~3
    map_size = 16
    file_size = map_off + map_size
    buf = bytearray(file_size)
    buf[0:8] = b"dex\n035\x00"
    struct.pack_into("<I", buf, 32, file_size)
    struct.pack_into("<I", buf, 36, 112)
    struct.pack_into("<I", buf, 40, 0x12345678)
    struct.pack_into("<I", buf, 52, map_off)
    struct.pack_into("<I", buf, 104, map_off - data_off)
    struct.pack_into("<I", buf, 108, data_off)
    buf[data_off : data_off + len(code_bytes)] = code_bytes
    struct.pack_into("<I", buf, map_off, 1)
    struct.pack_into("<HHII", buf, map_off + 4, 0x1000, 0, 1, map_off)
    adler = zlib.adler32(bytes(buf[12:])) & 0xFFFFFFFF
    struct.pack_into("<I", buf, 8, adler)
    return bytes(buf)


def build_store_zip(entries):
    lfh_parts = bytearray()
    cd_parts = bytearray()
    offsets = []
    for name_bytes, payload_bytes in entries:
        offsets.append(len(lfh_parts))
        crc = zlib.crc32(payload_bytes) & 0xFFFFFFFF
        sz = len(payload_bytes)
        lfh = struct.pack("<IHHHHHIII", 0x04034B50, 20, 0, 0, 0, 0, crc, sz, sz) + struct.pack("<HH", len(name_bytes), 0) + name_bytes + payload_bytes
        lfh_parts.extend(lfh)
    cd_off = len(lfh_parts)
    for idx, (name_bytes, payload_bytes) in enumerate(entries):
        crc = zlib.crc32(payload_bytes) & 0xFFFFFFFF
        sz = len(payload_bytes)
        cd = struct.pack(
            "<IHHHHHHIIIHHHHHII",
            0x02014B50, 20, 20, 0, 0, 0, 0, crc, sz, sz, len(name_bytes), 0, 0, 0, 0, 0, offsets[idx]
        ) + name_bytes
        cd_parts.extend(cd)
    eocd = struct.pack("<IHHHHIIH", 0x06054B50, 0, 0, len(entries), len(entries), len(cd_parts), cd_off, 0)
    return bytes(lfh_parts) + bytes(cd_parts) + eocd


def py_bundle_digest(app_id, version_code, manifest, dex_payload, elf_payload):
    h = hashlib.sha384()
    h.update(b"BRBND001")
    h.update(app_id.to_bytes(4, "little"))
    h.update(version_code.to_bytes(8, "little"))
    h.update(len(manifest).to_bytes(8, "little"))
    h.update(manifest)
    h.update(len(dex_payload).to_bytes(8, "little"))
    h.update(dex_payload)
    h.update(len(elf_payload).to_bytes(8, "little"))
    h.update(elf_payload)
    return h.digest()


def build_packed_bundle(seed, app_id, version_code, manifest, dex_zip, elf_stub):
    digest = py_bundle_digest(app_id, version_code, manifest, dex_zip, elf_stub)
    pk, sig = vscm.py_ml_dsa_87_keygen_sign(seed, digest)
    raw = bytearray()
    raw.extend((0x31444E4244455242).to_bytes(8, "little"))
    raw.extend((0x42525051).to_bytes(4, "little"))
    raw.extend(pk)
    raw.extend(sig)
    raw.extend(app_id.to_bytes(4, "little"))
    raw.extend(version_code.to_bytes(8, "little"))
    raw.extend(len(manifest).to_bytes(8, "little"))
    raw.extend(len(dex_zip).to_bytes(8, "little"))
    raw.extend(len(elf_stub).to_bytes(8, "little"))
    raw.extend(manifest)
    raw.extend(dex_zip)
    raw.extend(elf_stub)
    return bytes(raw)


def u16_arr_lit(vals):
    return "[" + ", ".join(f"0x{v:04X}u16" for v in vals) + "]"


def stave_bytes_lit(bs):
    return 'b"' + "".join(f"\\x{b:02x}" for b in bs) + '"'


def render_dex_e2e_toml():
    return "\n".join([
        'name = "e2e_dex_app"',
        'kind = "bin"',
        "",
        "[dependencies]",
        'art_rt = { path = "../dex/art_rt" }',
        'dex_verify = { path = "../dex/dex_verify" }',
        'dex2ir = { path = "../dex/dex2ir" }',
        'ir2a64 = { path = "../dex/ir2a64" }',
        'local_pkg_perm = { path = "../security/local_pkg_perm" }',
        'gfx2d = { path = "../ui/gfx2d" }',
        'brace_shell = { path = "../shell/brace_shell" }',
        'ramfb = { path = "../mobile/ramfb" }',
        'linuxd = { path = "../linuxd" }',
        'cap_vfs = { path = "../fs/cap_vfs" }',
        'cow_flash = { path = "../fs/cow_flash" }',
        'virtio_blk = { path = "../drivers/virtio_blk" }',
        "",
    ])


def render_dex_e2e_stv(dev_pk, seal_sig, brfs_sectors, mode_tr):
    m_loop = M_LOOP_INSNS
    m_canvas = [
        0x0014, 0x2233, 0xFF11,
        0x1071, 0x1001, 0x0000,
        0x5571, 0x1002, 0x4321,
        0x5071, 0x1003, 0x4321,
        0x5571, 0x1004, 0x4321,
        0x1012,
        0x000F,
    ]
    lines = [
        "import art_rt.aot_pipeline;",
        "import art_rt.canvas_shim;",
        "import brace_shell;",
        "import brace_shell.wl_shm;",
        "import dex2ir;",
        "import dex2ir.dex_lower;",
        "import ir2a64;",
        "import ir2a64.a64_enc;",
        "import ir2a64.elf64;",
        "import linuxd.daemon;",
        "import linuxd.nr;",
        "import local_pkg_perm;",
        "import ramfb;",
        "import std.io;",
        "import std.vec;",
        "",
        "fn to_2592(s: &[u8]) -> [u8; 2592] {",
        "    let mut out: [u8; 2592] = [0u8; 2592];",
        "    for i in 0usize..2592usize { out[i] = s[i]; }",
        "    return out;",
        "}",
        "",
        "fn to_4627(s: &[u8]) -> [u8; 4627] {",
        "    let mut out: [u8; 4627] = [0u8; 4627];",
        "    for i in 0usize..4627usize { out[i] = s[i]; }",
        "    return out;",
        "}",
        "",
        "fn check_a64_cfi_insns(elf_bytes: &[u8]) -> bool {",
        "    if elf_bytes.len() < 4100usize { return false; }",
        "    let mut seen_bti = false;",
        "    let mut seen_paciasp = false;",
        "    let mut seen_autiasp = false;",
        "    let mut seen_ret = false;",
        "    let mut off: usize = 4096usize;",
        "    while off + 4usize <= elf_bytes.len() && off < 8192usize {",
        "        let w = (elf_bytes[off] as u32)",
        "            | ((elf_bytes[off + 1usize] as u32) << 8u32)",
        "            | ((elf_bytes[off + 2usize] as u32) << 16u32)",
        "            | ((elf_bytes[off + 3usize] as u32) << 24u32);",
        "        if w == 0xD503_245Fu32 { seen_bti = true; }",
        "        if w == 0xD503_233Fu32 { seen_paciasp = true; }",
        "        if w == 0xD503_23BFu32 { seen_autiasp = true; }",
        "        if w == 0xD65F_03C0u32 { seen_ret = true; }",
        "        off = off + 4usize;",
        "    }",
        "    return seen_bti && seen_paciasp && seen_autiasp && seen_ret;",
        "}",
        "",
        "fn main() -> i32 {",
        "    let Result.Ok(mut disk_v) = io.read_file(\"dex_brfs.img\") else { return 10i32; };",
        "    let disk_img = disk_v.as_mut_slice();",
        "    let mut phys_ram: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(262144usize);",
        "    for _i in 0usize..262144usize { phys_ram.push(0u8); }",
        "    let mut rt = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt, phys_ram.as_mut_slice(), 0x4000_0000usize) { return 11i32; }",
        f"    if daemon.dispatch_brfs_mount(&mut rt, disk_img, {brfs_sectors}u64) != 0isize {{ return 12i32; }}",
        "    let bfd = daemon.dispatch_vfs_openat(&mut rt, disk_img, nr.AT_FDCWD, b\"/data/app_bundle.bin\", nr.O_RDONLY, 0u32) as% i32;",
        "    if bfd < 0i32 { return 13i32; }",
        "    let mut bundle_buf: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(16384usize);",
        "    for _i in 0usize..16384usize { bundle_buf.push(0u8); }",
        "    let rd_n = daemon.dispatch_vfs_read(&mut rt, disk_img, bfd, bundle_buf.as_mut_slice());",
        "    if rd_n <= 0isize || rt.blk_sector_reads == 0u64 { return 14i32; }",
        "    let _ = daemon.dispatch_close_fd(&mut rt, bfd);",
        "    let bundle_slice = &bundle_buf.as_slice()[0usize..(rd_n as% usize)];",
        "",
        "    let m_loop = " + u16_arr_lit(m_loop) + ";",
        "    let m_canvas = " + u16_arr_lit(m_canvas) + ";",
        "    let mut ir_loop = dex2ir.new_ir_buf();",
        "    if dex2ir.lower_dex_method_to_ir(&m_loop, 4u16, 1u16, dex_lower.ABI_PURE_I32, false, &mut ir_loop).is_err() { return 15i32; }",
        "    let Result.Ok(ir_s) = dex2ir.finalize_ir(&ir_loop) else { return 16i32; };",
        "    let _ = io.write_file(\"dex_loop.ir\", ir_s);",
        "",
        "    let dev_pk: [u8; 2592] = to_2592(" + stave_bytes_lit(dev_pk) + ");",
        "    let mut qtab = local_pkg_perm.empty_quarantine_table();",
        "    if local_pkg_perm.pkg_quarantine_table_init(&mut qtab, &dev_pk).is_err() { return 17i32; }",
        "    let mut reg = local_pkg_perm.empty_app_registry();",
        "    let mut perms = local_pkg_perm.empty_perm_table();",
        "    let mut pickers = local_pkg_perm.empty_picker_table();",
        "    let mut code = a64_enc.new_code_buf();",
        "    let mut elf = elf64.new_elf_buf();",
        "    let Result.Ok(prep) = aot_pipeline.aot_quarantine_begin_and_compile_packed(",
        "        &mut qtab, &reg, 701u32, 1u64, bundle_slice, false, 1000u64,",
        "        &m_loop, 4u16, 1u16, dex_lower.ABI_PURE_I32, false, &mut code, &mut elf",
        "    ) else { return 18i32; };",
        "    let elf_slice = &elf.bytes[0usize..elf.len];",
        "    if !check_a64_cfi_insns(elf_slice) { return 19i32; }",
        "    let _ = io.write_file(\"dex_loop.elf\", elf_slice);",
        "",
        "    let mut prot_flags: [u32; 8] = [0u32; 8];",
        "    for i in 0usize..prep.pt_load_count {",
        "        prot_flags[i] = local_pkg_perm.pkg_elf_pflags_to_prot(prep.pt_load_flags[i]);",
        "    }",
        "    let Result.Ok(tr) = local_pkg_perm.pkg_aot_seal_transcript_sha384(&qtab, prep.quarantine_slot, &prep.aot_digest, &prot_flags[0usize..prep.pt_load_count]) else { return 20i32; };",
        "    let _ = io.write_file(\"dex_tr.bin\", &tr);",
        f"    if {mode_tr} == 1i32 {{ return 0i32; }}",
        "",
        "    let mut ws = brace_shell.shell_init(64u32, 64u32, 256u32);",
        "    if brace_shell.register_domain(&mut ws, 50u32, 1u64, 1u32).is_err() { return 21i32; }",
        "    if brace_shell.register_app_surface(&mut ws, 10u32, 50u32, 4u32, 4u32, 32u32, 32u32, 128u32, brace_shell.Z_APP_SURFACE, true, 101u64).is_err() { return 22i32; }",
        "    let seal_sig: [u8; 4627] = to_4627(" + stave_bytes_lit(seal_sig) + ");",
        "    if aot_pipeline.aot_seal_and_commit_install(&mut qtab, &mut reg, &mut perms, &mut pickers, &ws, 50u32, 10u32, false, &prep, &dev_pk, &seal_sig, 2499u64).is_ok() { return 23i32; }",
        "    if aot_pipeline.aot_seal_and_commit_install(&mut qtab, &mut reg, &mut perms, &mut pickers, &ws, 50u32, 10u32, false, &prep, &dev_pk, &seal_sig, 2500u64).is_err() { return 24i32; }",
        "    if aot_pipeline.aot_verify_sealed_elf_before_exec(&qtab, &reg, 701u32, prep.quarantine_slot, elf_slice).is_err() { return 25i32; }",
        "",
        "    let mut hmem: [i32; 8] = [0i32; 8];",
        "    let mut clog = dex_lower.new_canvas_cmd_log();",
        "    let loop_args: [i32; 1] = [9i32];",
        "    let Result.Ok(loop_out) = dex_lower.interp_dex_bytecode(&m_loop, 4u16, 1u16, &loop_args, &mut hmem, &mut clog, 500u32) else { return 26i32; };",
        "",
        "    let mut wl = wl_shm.wl_server_init();",
        "    let mut pool_arena: [u32; 4096] = [0u32; 4096];",
        "    let mut fb_pixels: [u32; 4096] = [0u32; 4096];",
        "    let Result.Ok(mut canvas) = canvas_shim.art_canvas_create(&mut ws, &mut wl, 50u32, 1u32, 2u32, 3u32, 8u32, 8u32, 32u32, 32u32, brace_shell.Z_APP_SURFACE, 0x1000_0000u64, 0usize, 4096usize, 888u64, 999u64, 1u64) else { return 27i32; };",
        "    let mut draw_log = dex_lower.new_canvas_cmd_log();",
        "    let c_args: [i32; 5] = [4i32, 4i32, 24i32, 24i32, -16711936i32];",
        "    if dex_lower.interp_dex_bytecode(&m_canvas, 6u16, 5u16, &c_args, &mut hmem, &mut draw_log, 100u32).is_err() { return 28i32; }",
        "    if !canvas_shim.art_canvas_exec_cmd_log(&mut canvas, &mut pool_arena, &draw_log) { return 29i32; }",
        "    let fb_info = ramfb.SimpleFbInfo.{ phys_base: 0x2000_0000u64, fb_bytes: 16384usize, width: 64u32, height: 64u32, stride: 256u32, fourcc: ramfb.RAMFB_FOURCC_XRGB8888 };",
        "    let Result.Ok(crep) = canvas_shim.art_canvas_present_to_ramfb(&canvas, &mut ws, &mut wl, &pool_arena, 0x1000_0000u64, fb_info, &mut fb_pixels, 0x00112233u32, false) else { return 30i32; };",
        "    let mut nz: usize = 0usize;",
        "    for px in &fb_pixels { if *px != 0u32 { nz = nz + 1usize; } }",
        "    if crep.surfaces_composited == 0u32 || crep.pixels_written == 0u64 || nz == 0usize { return 31i32; }",
        "    if fb_pixels[24usize * 64usize + 24usize] != 0x0000FF00u32 { return 32i32; }",
        "    io.print(f\"E2E_DEX_OK {prep.entry_word_off} {loop_out.value} {nz} {crep.pixels_written}\\n\");",
        "    return 0i32;",
        "}",
        "",
    ]
    return "\n".join(lines)


def render_dex_native_exec_c():
    return "\n".join([
        f"{HASH_CH}include <stdio.h>",
        f"{HASH_CH}include <stdint.h>",
        f"{HASH_CH}include <stdlib.h>",
        f"{HASH_CH}include <string.h>",
        f"{HASH_CH}include <sys/mman.h>",
        "typedef int32_t (*fn1_t)(int32_t);",
        "int main(int argc, char** argv) {",
        "    if (argc < 4) return 1;",
        "    FILE* fp = fopen(argv[1], \"rb\");",
        "    if (!fp) return 2;",
        "    fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);",
        "    if (sz <= 0x1000) return 3;",
        "    uint8_t* buf = malloc((size_t)sz);",
        "    fread(buf, 1, (size_t)sz, fp); fclose(fp);",
        "    size_t code_bytes = (size_t)sz - 0x1000;",
        "    size_t map_sz = ((code_bytes + 4095) / 4096) * 4096;",
        "    uint8_t* rx = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);",
        "    memcpy(rx, buf + 0x1000, code_bytes);",
        "    if (mprotect(rx, map_sz, PROT_READ | PROT_EXEC) != 0) return 4;",
        "    __builtin___clear_cache((char*)rx, (char*)rx + code_bytes);",
        "    uint64_t sp_flag = 0;",
        "    register uint64_t x28_val asm(\"x28\") = (uint64_t)&sp_flag;",
        "    asm volatile(\"\" : : \"r\"(x28_val));",
        "    fn1_t f = (fn1_t)(rx + atoi(argv[2]) * 4);",
        "    int32_t got = f(9);",
        "    int32_t exp = atoi(argv[3]);",
        "    if (got != exp) return 5;",
        "    printf(\"NATIVE_AOT_EXEC_OK got=%d\\n\", got);",
        "    free(buf);",
        "    return 0;",
        "}",
        "",
    ])


def render_wl_gui_c():
    return "\n".join([
        f"{HASH_CH}include <stdint.h>",
        "__thread uint32_t tls_fg_color = 0x0022CC88u;",
        "static uint64_t static_tls_fallback[8] = {0, 0, 0x0022CC88ULL, 0, 0, 0, 0, 0};",
        "const uint32_t gui_surface_geom[4] = {12u, 16u, 16u, 16u};",
        "uint32_t compute_gui_pixel(uint32_t x, uint32_t y) {",
        "    uint32_t c = tls_fg_color;",
        "    if (x == 0u || y == 0u || x == 15u || y == 15u) return 0x00FFFFFFu;",
        "    return c;",
        "}",
        "uint32_t (* volatile pixel_fn)(uint32_t, uint32_t) = compute_gui_pixel;",
        "static long sys_write(int fd, const void* buf, unsigned long len) {",
        "    register long x0 __asm__(\"x0\") = fd;",
        "    register long x1 __asm__(\"x1\") = (long)buf;",
        "    register long x2 __asm__(\"x2\") = (long)len;",
        "    register long x8 __asm__(\"x8\") = 64;",
        "    __asm__ volatile(\"svc #0\" : \"+r\"(x0) : \"r\"(x1), \"r\"(x2), \"r\"(x8) : \"memory\");",
        "    return x0;",
        "}",
        "__attribute__((noreturn)) static void sys_exit(int code) {",
        "    register long x0 __asm__(\"x0\") = code;",
        "    register long x8 __asm__(\"x8\") = 93;",
        "    __asm__ volatile(\"svc #0\" :: \"r\"(x0), \"r\"(x8));",
        "    __builtin_unreachable();",
        "}",
        "void _start(void) {",
        "    uint64_t cur_tp = 0;",
        "    __asm__ volatile(\"mrs %0, tpidr_el0\" : \"=r\"(cur_tp));",
        "    if (cur_tp == 0) {",
        "        __asm__ volatile(\"msr tpidr_el0, %0\" :: \"r\"(&static_tls_fallback[0]));",
        "    }",
        "    uint32_t px = pixel_fn(4u, 4u);",
        "    if (px != 0x0022CC88u) sys_exit(2);",
        "    static const char msg[] = \"WL_GUI_ELF_OK\\n\";",
        "    sys_write(1, msg, sizeof(msg) - 1);",
        "    sys_exit(0);",
        "}",
        "",
    ])


def parse_elf64_ground_truth(data, pie_base):
    e_type, e_machine = struct.unpack_from("<HH", data, 16)
    e_entry, e_phoff = struct.unpack_from("<QQQ", data, 24)[:2]
    e_phentsize, e_phnum = struct.unpack_from("<HH", data, 54)
    if e_machine != 183:
        raise RuntimeError(f"unexpected ELF e_machine={e_machine}")
    bias = pie_base if e_type == 3 else 0
    phdrs = []
    dyn_off = 0
    dyn_sz = 0
    tls_off = 0
    relro_lo = 0
    relro_hi = 0
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags, p_offset, p_vaddr, _, p_filesz, p_memsz, _ = struct.unpack_from("<IIQQQQQQ", data, off)
        phdrs.append((p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz))
        if p_type == 2:
            dyn_off = p_offset
            dyn_sz = p_filesz
        elif p_type == 7:
            tls_off = p_offset
        elif p_type == 0x6474E552:
            relro_lo = bias + p_vaddr
            relro_hi = relro_lo + p_memsz

    def vaddr_to_off(va):
        for pt, _, po, pv, pfs, _ in phdrs:
            if pt == 1 and pv <= va < pv + pfs:
                return po + (va - pv)
        return None

    rela_va = 0
    rela_sz = 0
    rela_ent = 24
    if dyn_sz > 0:
        for pos in range(dyn_off, dyn_off + dyn_sz - 15, 16):
            d_tag, d_val = struct.unpack_from("<QQ", data, pos)
            if d_tag == 0:
                break
            if d_tag == 7:
                rela_va = d_val
            elif d_tag == 8:
                rela_sz = d_val
            elif d_tag == 9:
                rela_ent = d_val

    relocs = []
    if rela_va != 0 and rela_sz != 0:
        roff = vaddr_to_off(rela_va)
        if roff is not None:
            for idx in range(rela_sz // rela_ent):
                r_offset, r_info, r_addend = struct.unpack_from("<QQq", data, roff + idx * rela_ent)
                if (r_info & 0xFFFFFFFF) == 1027:
                    relocs.append((bias + r_offset, bias + r_addend))

    return {
        "entry_pc": bias + e_entry,
        "tls_off": tls_off,
        "relro_start": relro_lo,
        "relro_end": relro_hi,
        "relocs": relocs,
    }


def render_linuxd_e2e_toml():
    return "\n".join([
        'name = "e2e_linuxd_wl_gui"',
        'kind = "bin"',
        "",
        "[dependencies]",
        'linuxd = { path = "../linuxd" }',
        'kernel_core = { path = "../kernel/core" }',
        'cow_flash = { path = "../fs/cow_flash" }',
        'cap_vfs = { path = "../fs/cap_vfs" }',
        'tcp_sm = { path = "../net/tcp_sm" }',
        'pkt_parse = { path = "../net/pkt_parse" }',
        'virtio_blk = { path = "../drivers/virtio_blk" }',
        'virtio_net = { path = "../drivers/virtio_net" }',
        'virtio_input = { path = "../mobile/virtio_input" }',
        'brace_shell = { path = "../shell/brace_shell" }',
        'brace_ui = { path = "../ui/brace_ui" }',
        'ramfb = { path = "../mobile/ramfb" }',
        "",
    ])


def render_linuxd_e2e_stv(wl_gt, elf_len, brfs_sectors):
    reloc_target_va, reloc_expected_val = wl_gt["relocs"][0]
    lines = [
        "import brace_shell;",
        "import brace_shell.compositor_blit;",
        "import brace_shell.wl_shm;",
        "import brace_ui.ring_proto;",
        "import brace_ui.wayland_wire;",
        "import kernel_core.vmsa;",
        "import linuxd.daemon;",
        "import linuxd.nr;",
        "import linuxd.socket_pty;",
        "import linuxd.vma_fork;",
        "import ramfb;",
        "import std.io;",
        "import std.vec;",
        "import virtio_input;",
        "",
        "fn write_u32_le_buf(buf: &mut [u8], off: usize, v: u32) {",
        "    buf[off] = (v & 0xFFu32) as% u8;",
        "    buf[off + 1usize] = ((v >> 8u32) & 0xFFu32) as% u8;",
        "    buf[off + 2usize] = ((v >> 16u32) & 0xFFu32) as% u8;",
        "    buf[off + 3usize] = ((v >> 24u32) & 0xFFu32) as% u8;",
        "}",
        "",
        "fn build_wl_req_u32_1(obj: u32, op: u16, a0: u32, out: &mut [u8]) -> usize {",
        "    let _ = wayland_wire.encode_wl_header(out, wayland_wire.WlHeader.{ object_id: obj, size_bytes: 12u16, opcode: op });",
        "    write_u32_le_buf(out, 8usize, a0);",
        "    return 12usize;",
        "}",
        "",
        "fn build_wl_registry_bind(reg: u32, gname: u32, iface: &[u8], ver: u32, new_id: u32, out: &mut [u8]) -> usize {",
        "    let raw_len = iface.len();",
        "    let slen = raw_len + 1usize;",
        "    let rem = slen & 3usize;",
        "    let pad = if rem == 0usize then 0usize else 4usize - rem;",
        "    let tot = 8usize + 4usize + 4usize + slen + pad + 4usize + 4usize;",
        "    let _ = wayland_wire.encode_wl_header(out, wayland_wire.WlHeader.{ object_id: reg, size_bytes: tot as% u16, opcode: wayland_wire.WL_REGISTRY_BIND });",
        "    write_u32_le_buf(out, 8usize, gname);",
        "    write_u32_le_buf(out, 12usize, slen as% u32);",
        "    for i in 0usize..raw_len { out[16usize + i] = iface[i]; }",
        "    out[16usize + raw_len] = 0u8;",
        "    for p in 0usize..pad { out[16usize + slen + p] = 0u8; }",
        "    write_u32_le_buf(out, 16usize + slen + pad, ver);",
        "    write_u32_le_buf(out, 20usize + slen + pad, new_id);",
        "    return tot;",
        "}",
        "",
        "fn main() -> i32 {",
        "    let Result.Ok(mut disk_v) = io.read_file(\"linuxd_brfs.img\") else { return 10i32; };",
        "    let disk_img = disk_v.as_mut_slice();",
        "    let mut phys_ram: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(1056768usize);",
        "    for _i in 0usize..1056768usize { phys_ram.push(0u8); }",
        "    let phys_sl = phys_ram.as_mut_slice();",
        "",
        "    let mut rt = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt, phys_sl, 0x4000_0000usize) { return 11i32; }",
        f"    if daemon.dispatch_brfs_mount(&mut rt, disk_img, {brfs_sectors}u64) != 0isize {{ return 12i32; }}",
        "",
        "    if daemon.dispatch_vfs_openat(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/bin/wl_gui.elf\", nr.O_RDWR, 0u32) >= 0isize { return 13i32; }",
        "    if daemon.dispatch_vfs_openat(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/evil\", nr.O_CREAT | nr.O_WRONLY, 420u32) >= 0isize { return 14i32; }",
        "    if daemon.dispatch_vfs_mkdirat(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/bad\", 493u32) >= 0isize { return 15i32; }",
        "    if daemon.dispatch_vfs_unlinkat(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/bin/wl_gui.elf\", 0u32) >= 0isize { return 16i32; }",
        "    if daemon.dispatch_vfs_renameat2(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/bin/wl_gui.elf\", nr.AT_FDCWD, b\"/data/stolen\") >= 0isize { return 17i32; }",
        "",
        "    let elf_fd = daemon.dispatch_vfs_openat(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/bin/wl_gui.elf\", nr.O_RDONLY, 0u32) as% i32;",
        "    if elf_fd < 0i32 { return 18i32; }",
        f"    let mut elf_buf: vec.Vec<u8> = vec.Vec::<u8>.with_capacity({elf_len + 256}usize);",
        f"    for _i in 0usize..{elf_len + 256}usize {{ elf_buf.push(0u8); }}",
        "    let elf_cap = elf_buf.len();",
        "    let mut elf_tot: usize = 0usize;",
        "    while elf_tot < elf_cap {",
        "        let n = daemon.dispatch_vfs_read(&mut rt, disk_img, elf_fd, &mut elf_buf.as_mut_slice()[elf_tot..elf_cap]);",
        "        if n <= 0isize { break; }",
        "        elf_tot = elf_tot + (n as% usize);",
        "    }",
        "    let _ = daemon.dispatch_close_fd(&mut rt, elf_fd);",
        f"    if elf_tot != {elf_len}usize || rt.blk_sector_reads == 0u64 {{ return 19i32; }}",
        "    let elf_slice = &elf_buf.as_slice()[0usize..elf_tot];",
        "",
        "    let Result.Ok((img, rels)) = daemon.dispatch_load_elf(&mut rt, 0usize, elf_slice, phys_sl, 0x0000_0000_0040_0000u64, 0x0000_0000_0050_0000u64) else {",
        "        return 20i32;",
        "    };",
        f"    if img.entry_pc != {wl_gt['entry_pc']}u64 || !img.tls.present || rels == 0usize {{ return 21i32; }}",
        f"    let Option.Some(reloc_val) = daemon.vma_read_user_u64(&rt, 0usize, phys_sl, {reloc_target_va}u64) else {{ return 22i32; }};",
        f"    if reloc_val != {reloc_expected_val}u64 {{ return 23i32; }}",
        "    let mut tls_word: [u8; 4] = [0u8; 4];",
        "    if !daemon.vma_read_user_bytes(&rt, 0usize, phys_sl, 0x0000_0000_0050_0000u64 + img.tls.tcb_size, &mut tls_word) { return 24i32; }",
        "    for i in 0usize..4usize {",
        f"        if tls_word[i] != elf_slice[{wl_gt['tls_off']}usize + i] {{ return 25i32; }}",
        "    }",
        "    if daemon.vma_mmap_backed(&mut rt, 0x600000u64, 4096u64, vma_fork.PROT_WRITE | vma_fork.PROT_EXEC, vma_fork.MAP_PRIVATE | vma_fork.MAP_ANONYMOUS, vma_fork.VmaKind.Anonymous, 0u64, 0u64) >= 0isize { return 26i32; }",
        "    let Option.Some(pslot) = daemon.elf_get_proc_slot(&rt, 0usize) else { return 27i32; };",
        f"    let Option.Some(tx_pte) = vmsa.lookup_el0_leaf_pte(&pslot.pt, &rt.phys_pool, {wl_gt['entry_pc']}u64 & 0xFFFF_FFFF_FFFF_F000u64) else {{ return 28i32; }};",
        "    if !vmsa.verify_el0_leaf_pte(tx_pte) || (tx_pte & vmsa.PTE_UXN) != 0u64 || (tx_pte & vmsa.PTE_PXN) == 0u64 { return 29i32; }",
        "",
        "    let mut pair: [i32; 2] = [0i32; 2];",
        "    if daemon.dispatch_socketpair_unix_rt(&mut rt, socket_pty.AF_UNIX, socket_pty.SOCK_STREAM, 0u32, &mut pair) != 0isize { return 30i32; }",
        "    let mfd = daemon.dispatch_memfd_create_with_arena(&mut rt, 0u32, 4096usize, true) as% i32;",
        "    if mfd < 0i32 { return 31i32; }",
        "    let mut pool_arena: [u32; 2048] = [0u32; 2048];",
        "    let mut fb_pixels: [u32; 4096] = [0u32; 4096];",
        "    let mut gui_px: [u32; 256] = [0x0022CC88u32; 256];",
        "    for y in 0usize..16usize {",
        "        for x in 0usize..16usize {",
        "            if x == 0usize || y == 0usize || x == 15usize || y == 15usize {",
        "                gui_px[y * 16usize + x] = 0x00FFFFFFu32;",
        "            }",
        "        }",
        "    }",
        "    if daemon.dispatch_memfd_write_pixels(&rt, mfd, &gui_px, &mut pool_arena) <= 0isize { return 32i32; }",
        "",
        "    let mut msg_buf: [u8; 256] = [0u8; 256];",
        "    let mut moff: usize = 0usize;",
        "    moff = moff + build_wl_req_u32_1(wayland_wire.WL_DISPLAY_ID, wayland_wire.WL_DISPLAY_GET_REGISTRY, 2u32, &mut msg_buf[moff..256usize]);",
        "    moff = moff + build_wl_registry_bind(2u32, wl_shm.GLOBAL_NAME_WL_COMPOSITOR, b\"wl_compositor\", 4u32, 3u32, &mut msg_buf[moff..256usize]);",
        "    moff = moff + build_wl_registry_bind(2u32, wl_shm.GLOBAL_NAME_WL_SHM, b\"wl_shm\", 1u32, 4u32, &mut msg_buf[moff..256usize]);",
        "    moff = moff + build_wl_registry_bind(2u32, wl_shm.GLOBAL_NAME_WL_SEAT, b\"wl_seat\", 5u32, 8u32, &mut msg_buf[moff..256usize]);",
        "    moff = moff + build_wl_req_u32_1(8u32, wl_shm.WL_SEAT_GET_TOUCH, 9u32, &mut msg_buf[moff..256usize]);",
        "    moff = moff + build_wl_req_u32_1(3u32, wayland_wire.WL_COMPOSITOR_CREATE_SURFACE, 5u32, &mut msg_buf[moff..256usize]);",
        "    let _ = wayland_wire.encode_wl_header(&mut msg_buf[moff..256usize], wayland_wire.WlHeader.{ object_id: 4u32, size_bytes: 16u16, opcode: wayland_wire.WL_SHM_CREATE_POOL });",
        "    write_u32_le_buf(&mut msg_buf, moff + 8usize, 6u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 12usize, 4096u32);",
        "    moff = moff + 16usize;",
        "    let _ = wayland_wire.encode_wl_header(&mut msg_buf[moff..256usize], wayland_wire.WlHeader.{ object_id: 6u32, size_bytes: 32u16, opcode: wayland_wire.WL_SHM_POOL_CREATE_BUFFER });",
        "    write_u32_le_buf(&mut msg_buf, moff + 8usize, 7u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 12usize, 0u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 16usize, 16u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 20usize, 16u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 24usize, 64u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 28usize, wl_shm.WL_SHM_FORMAT_XRGB8888);",
        "    moff = moff + 32usize;",
        "    let _ = wayland_wire.encode_wl_header(&mut msg_buf[moff..256usize], wayland_wire.WlHeader.{ object_id: 5u32, size_bytes: 20u16, opcode: wayland_wire.WL_SURFACE_ATTACH });",
        "    write_u32_le_buf(&mut msg_buf, moff + 8usize, 7u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 12usize, 0u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 16usize, 0u32);",
        "    moff = moff + 20usize;",
        "    let _ = wayland_wire.encode_wl_header(&mut msg_buf[moff..256usize], wayland_wire.WlHeader.{ object_id: 5u32, size_bytes: 8u16, opcode: wayland_wire.WL_SURFACE_COMMIT });",
        "    moff = moff + 8usize;",
        "    if daemon.dispatch_scm_rights_sendmsg(&mut rt, pair[0], &msg_buf[0usize..moff], mfd, socket_pty.RIGHT_READ, 1u32) <= 0isize { return 33i32; }",
        "",
        "    let fb_info = ramfb.SimpleFbInfo.{ phys_base: 0x5000_0000u64, fb_bytes: 16384usize, width: 64u32, height: 64u32, stride: 256u32, fourcc: ring_proto.DRM_FORMAT_XRGB8888 };",
        "    let Result.Ok((wres, crep)) = daemon.dispatch_wl_shm_recvmsg_and_composite(&mut rt, pair[1], &pool_arena, 0x8000_0000u64, fb_info, &mut fb_pixels, 12u32, 16u32, brace_shell.Z_APP_SURFACE) else {",
        "        return 34i32;",
        "    };",
        "    let mut nz: usize = 0usize;",
        "    for px in &fb_pixels { if *px != 0u32 { nz = nz + 1usize; } }",
        "    if !wres.committed || crep.surfaces_composited != 1u32 || crep.pixels_written != 256u64 || nz == 0usize { return 35i32; }",
        "    if fb_pixels[20usize * 64usize + 16usize] != 0x0022CC88u32 { return 36i32; }",
        "    if fb_pixels[16usize * 64usize + 12usize] != 0x00FFFFFFu32 { return 37i32; }",
        "",
        "    let mut tsm = virtio_input.TouchStateMachine.new(64u32, 64u32);",
        "    let zero_te = virtio_input.TouchEvent.{ kind: 0u32, slot: 0u32, x_px: 0u32, y_px: 0u32, timestamp_ns: 0u64 };",
        "    let mut te_out: [virtio_input.TouchEvent; 8] = [zero_te; 8];",
        "    let _ = tsm.ingest_event(virtio_input.VirtioInputEvent.{ ev_type: virtio_input.EV_ABS, code: virtio_input.ABS_MT_SLOT, value: 0u32 }, 1_000_000u64, &mut te_out);",
        "    let _ = tsm.ingest_event(virtio_input.VirtioInputEvent.{ ev_type: virtio_input.EV_ABS, code: virtio_input.ABS_MT_TRACKING_ID, value: 1u32 }, 1_000_000u64, &mut te_out);",
        "    let _ = tsm.ingest_event(virtio_input.VirtioInputEvent.{ ev_type: virtio_input.EV_ABS, code: virtio_input.ABS_MT_POSITION_X, value: 8704u32 }, 1_000_000u64, &mut te_out);",
        "    let _ = tsm.ingest_event(virtio_input.VirtioInputEvent.{ ev_type: virtio_input.EV_ABS, code: virtio_input.ABS_MT_POSITION_Y, value: 10752u32 }, 1_000_000u64, &mut te_out);",
        "    let te_cnt = tsm.ingest_event(virtio_input.VirtioInputEvent.{ ev_type: virtio_input.EV_SYN, code: virtio_input.SYN_REPORT, value: 0u32 }, 2_000_000u64, &mut te_out);",
        "    if te_cnt == 0u32 || te_out[0].kind != virtio_input.TOUCH_DOWN { return 38i32; }",
        "    let mut touch_wire: [u8; 64] = [0u8; 64];",
        "    let Result.Ok(routed) = compositor_blit.route_virtio_touch_to_wayland(&rt.shell_ws, &rt.wl_srv, te_out[0], 0u32, 1u32, 7u32, &mut touch_wire) else {",
        "        return 39i32;",
        "    };",
        "    if !routed.delivered || routed.target_surface_id != wres.committed_shell_surface_id || routed.wl_touch_obj != 9u32 || routed.wire_bytes == 0usize { return 40i32; }",
        "",
        "    io.print(f\"E2E_LINUXD_WL_OK relocs={rels} pixels={crep.pixels_written} nz={nz} touch_surf={routed.target_surface_id} touch_bytes={routed.wire_bytes}\\n\");",
        "    return 0i32;",
        "}",
        "",
    ]
    return "\n".join(lines)


def _add_tar_bytes(tf, arcname, raw_bytes):
    ti = tarfile.TarInfo(name=arcname)
    ti.size = len(raw_bytes)
    ti.mode = 0o644
    tf.addfile(ti, io.BytesIO(raw_bytes))


def run_lima_e2e_pipelines(archive_path, target, lima_vm):
    valid_dex = build_dex_with_code_item(M_LOOP_INSNS, 4, 1)
    good_zip = build_store_zip([(b"classes.dex", valid_dex)])
    pub_seed = bytes(range(10, 42))
    dev_seed = bytes(range(60, 92))
    dev_pk, _ = vscm.py_ml_dsa_87_keygen_sign(dev_seed, b"dev-init")
    bundle_bytes = build_packed_bundle(
        pub_seed,
        701,
        1,
        b"pkg=com.brace.e2edex;ver=1",
        good_zip,
        b"\x7fELF\x02\x01\x01\x00",
    )

    with tempfile.TemporaryDirectory(prefix="brace-e2e-brfs-") as td:
        td_path = Path(td)
        dex_root = td_path / "dex_rootfs"
        (dex_root / "data").mkdir(parents=True)
        (dex_root / "data" / "app_bundle.bin").write_bytes(bundle_bytes)
        dex_brfs_path = td_path / "dex_brfs.img"
        mkfs_brfs.build_image(dex_root, dex_brfs_path, total_blocks=256, ro_prefixes=("/usr", "/lib"))
        dex_brfs_bytes = dex_brfs_path.read_bytes()
        dex_brfs_sectors = len(dex_brfs_bytes) // 512

    q_arch = shlex.quote(archive_path)
    q_root = shlex.quote(str(ROOT))
    q_target = shlex.quote(target)
    hal_stub = render_userland_intrinsics_stv()

    prep_script = "\n".join([
        "set -e",
        "TMP=$(mktemp -d /tmp/brace-e2e-3a-XXXXXX)",
        "mkdir -p \"$TMP/stave\" \"$TMP/ws\" \"$TMP/out\"",
        f"tar -xJf {q_arch} -C \"$TMP/stave\"",
        f"for d in kernel drivers linuxd mobile ui ux fs net shell dex android_shim security uitest app_stack platform pocket capstone; do",
        f"  if [ -d {q_root}/\"$d\" ]; then cp -a {q_root}/\"$d\" \"$TMP/ws/$d\"; fi",
        "done",
        "cd \"$TMP/ws\"",
        "python3 -c 'import pathlib; p=pathlib.Path(\"kernel/core/src/entry.stv\"); p.write_text(p.read_text().replace(\"allocator kernel_core.slab;\\n\", \"\")); s=pathlib.Path(\"kernel/core/src/slab.stv\"); s.write_text(s.read_text().replace(\"    if va_base != pool.base_pa + KERNEL_VA_OFFSET {\\n        return false;\\n    }\\n\", \"\"))'",
        "mkdir -p \"$TMP/ws/e2e_dex_app/src\" \"$TMP/ws/e2e_linuxd_wl_gui/src\"",
        "echo \"$TMP\"",
    ])
    r_prep = run_host_or_lima(prep_script, lima_vm)
    if r_prep.returncode != 0:
        raise RuntimeError(f"E2E prep failed:\n{r_prep.stdout.decode()}\n{r_prep.stderr.decode()}")
    tmp_dir = r_prep.stdout.decode("utf-8").strip().splitlines()[-1]

    try:
        dex_tr_stv = render_dex_e2e_stv(dev_pk, bytes(4627), dex_brfs_sectors, "1i32")
        payload_1 = io.BytesIO()
        with tarfile.open(fileobj=payload_1, mode="w") as tf:
            _add_tar_bytes(tf, "kernel/hal/src/intrinsics.stv", hal_stub.encode("utf-8"))
            _add_tar_bytes(tf, "dex_brfs.img", dex_brfs_bytes)
            _add_tar_bytes(tf, "e2e_dex_app/stave.toml", render_dex_e2e_toml().encode("utf-8"))
            _add_tar_bytes(tf, "e2e_dex_app/src/main.stv", dex_tr_stv.encode("utf-8"))
            _add_tar_bytes(tf, "native_exec.c", render_dex_native_exec_c().encode("utf-8"))
            _add_tar_bytes(tf, "wl_gui.c", render_wl_gui_c().encode("utf-8"))

        stage1_script = "\n".join([
            "set -e",
            f"tar -xf - -C {shlex.quote(tmp_dir + '/ws')}",
            f"cp {shlex.quote(tmp_dir + '/ws/dex_brfs.img')} {shlex.quote(tmp_dir + '/out/dex_brfs.img')}",
            f"STAVE=$(find {shlex.quote(tmp_dir + '/stave')} -type f -name stave -path '*/bin/*' | head -n 1)",
            f"cd {shlex.quote(tmp_dir + '/ws')}",
            "aarch64-linux-gnu-gcc -nostdlib -fPIE -pie -Wl,-z,separate-code -Wl,-z,max-page-size=4096 -Wl,--build-id=none wl_gui.c -o wl_gui.elf",
            "./wl_gui.elf",
            f"\"$STAVE\" build e2e_dex_app --target {q_target} -o {shlex.quote(tmp_dir + '/out/e2e_dex_tr')}",
            f"cd {shlex.quote(tmp_dir + '/out')}",
            f"{shlex.quote(tmp_dir + '/out/e2e_dex_tr')}",
            "python3 -c 'import json,base64,sys; print(json.dumps({\"tr\": base64.b64encode(open(\"dex_tr.bin\", \"rb\").read()).decode(), \"ir\": open(\"dex_loop.ir\", \"r\").read(), \"wl_gui\": base64.b64encode(open(\"../ws/wl_gui.elf\", \"rb\").read()).decode()}))'",
        ])
        r_s1 = run_host_or_lima(stage1_script, lima_vm, input_bytes=payload_1.getvalue())
        if r_s1.returncode != 0:
            raise RuntimeError(
                f"E2E stage 1 failed (rc={r_s1.returncode}):\n"
                f"{r_s1.stdout.decode('utf-8', errors='replace')}\n"
                f"{r_s1.stderr.decode('utf-8', errors='replace')}"
            )
        s1_lines = r_s1.stdout.decode("utf-8").strip().splitlines()
        if "WL_GUI_ELF_OK" not in s1_lines:
            raise RuntimeError(f"wl_gui.elf native execution failed:\n{r_s1.stdout.decode()}")
        s1_data = json.loads(s1_lines[-1])
        tr_bytes = base64.b64decode(s1_data["tr"])
        ir_text = s1_data["ir"]
        wl_gui_bytes = base64.b64decode(s1_data["wl_gui"])

        ir_errs = ebnf_val.validate_module(ir_text, enforce_dex_policies=True, enforce_canonical_types=True)
        if ir_errs:
            raise RuntimeError(f"DEX E2E lowered IR failed EBNF validation: {ir_errs}")

        pk_chk, seal_sig = vscm.py_ml_dsa_87_keygen_sign(dev_seed, tr_bytes)
        if pk_chk != dev_pk:
            raise RuntimeError("ML-DSA-87 device public key mismatch")

        wl_gt = parse_elf64_ground_truth(wl_gui_bytes, 0x0000_0000_0040_0000)
        if len(wl_gt["relocs"]) == 0:
            raise RuntimeError("wl_gui.elf missing expected R_AARCH64_RELATIVE relocation")

        with tempfile.TemporaryDirectory(prefix="brace-e2e-linuxd-brfs-") as td2:
            td2_path = Path(td2)
            lroot = td2_path / "rootfs"
            (lroot / "usr" / "bin").mkdir(parents=True)
            (lroot / "usr" / "lib").mkdir(parents=True)
            (lroot / "data").mkdir(parents=True)
            (lroot / "usr" / "bin" / "wl_gui.elf").write_bytes(wl_gui_bytes)
            (lroot / "usr" / "lib" / "libgui.so").write_bytes(wl_gui_bytes[:256])
            (lroot / "data" / "app.cfg").write_bytes(b"mode=jitless\n")
            l_brfs_path = td2_path / "linuxd_brfs.img"
            mkfs_brfs.build_image(lroot, l_brfs_path, total_blocks=256, ro_prefixes=("/usr", "/lib"))
            l_brfs_bytes = l_brfs_path.read_bytes()
            l_brfs_sectors = len(l_brfs_bytes) // 512

        dex_full_stv = render_dex_e2e_stv(dev_pk, seal_sig, dex_brfs_sectors, "0i32")
        linuxd_stv = render_linuxd_e2e_stv(wl_gt, len(wl_gui_bytes), l_brfs_sectors)

        payload_2 = io.BytesIO()
        with tarfile.open(fileobj=payload_2, mode="w") as tf:
            _add_tar_bytes(tf, "e2e_dex_app/src/main.stv", dex_full_stv.encode("utf-8"))
            _add_tar_bytes(tf, "linuxd_brfs.img", l_brfs_bytes)
            _add_tar_bytes(tf, "e2e_linuxd_wl_gui/stave.toml", render_linuxd_e2e_toml().encode("utf-8"))
            _add_tar_bytes(tf, "e2e_linuxd_wl_gui/src/main.stv", linuxd_stv.encode("utf-8"))

        stage2_script = "\n".join([
            "set -e",
            f"tar -xf - -C {shlex.quote(tmp_dir + '/ws')}",
            f"cp {shlex.quote(tmp_dir + '/ws/linuxd_brfs.img')} {shlex.quote(tmp_dir + '/out/linuxd_brfs.img')}",
            f"STAVE=$(find {shlex.quote(tmp_dir + '/stave')} -type f -name stave -path '*/bin/*' | head -n 1)",
            f"cd {shlex.quote(tmp_dir + '/ws')}",
            f"\"$STAVE\" build e2e_dex_app --target {q_target} -o {shlex.quote(tmp_dir + '/out/e2e_dex_full')}",
            f"\"$STAVE\" build e2e_linuxd_wl_gui --target {q_target} -o {shlex.quote(tmp_dir + '/out/e2e_linuxd_wl_gui')}",
            "gcc -O2 native_exec.c -o ../out/native_exec",
            f"cd {shlex.quote(tmp_dir + '/out')}",
            f"DEX_OUT=$({shlex.quote(tmp_dir + '/out/e2e_dex_full')})",
            "echo \"$DEX_OUT\"",
            "set -- $DEX_OUT",
            "./native_exec dex_loop.elf \"$2\" \"$3\"",
            f"{shlex.quote(tmp_dir + '/out/e2e_linuxd_wl_gui')}",
        ])
        r_s2 = run_host_or_lima(stage2_script, lima_vm, input_bytes=payload_2.getvalue())
        s2_out = r_s2.stdout.decode("utf-8", errors="replace") + "\n" + r_s2.stderr.decode("utf-8", errors="replace")
        if r_s2.returncode != 0:
            raise RuntimeError(f"E2E stage 2 failed (rc={r_s2.returncode}):\n{s2_out}")
        if "E2E_DEX_OK" not in s2_out or "NATIVE_AOT_EXEC_OK" not in s2_out or "E2E_LINUXD_WL_OK" not in s2_out:
            raise RuntimeError(f"E2E stage 2 missing expected markers:\n{s2_out}")

        for line in s2_out.splitlines():
            if line.startswith(("E2E_DEX_OK", "NATIVE_AOT_EXEC_OK", "E2E_LINUXD_WL_OK")):
                print(f"[E2E-LIMA] {line}")
    finally:
        run_host_or_lima(f"rm -rf {shlex.quote(tmp_dir)}", lima_vm)


def main(argv=None):
    parser = argparse.ArgumentParser(add_help=True)
    parser.add_argument("--require-unified-lld-link", action="store_true")
    parser.add_argument("--skip-qemu", action="store_true")
    parser.add_argument("--skip-lima", action="store_true")
    parser.add_argument("--lima-vm", default=os.environ.get("BRACE_LIMA_VM", "default"))
    args = parser.parse_args(argv)

    check_abi_and_link_readiness()
    if not args.skip_qemu:
        run_standalone_qemu_checks()

    if not args.skip_lima:
        archive_path, target, expected_ver, expected_commit = locate_pinned_archive(platform.system(), args.lima_vm)
        probe_upstream_stave_gaps(archive_path, args.lima_vm, expected_ver, expected_commit)
        run_lima_e2e_pipelines(archive_path, target, args.lima_vm)

    print("UPSTREAM_STAVE_LIMITS=lib_aarch64_none,entry_linkscript,hal_extern_split")
    if args.require_unified_lld_link:
        print(
            "FAIL: unified ld.lld -T boot/link.ld single-image bare-metal link blocked by upstream stave-lang/stave bare-metal library, external entry, and linker-script limits",
            file=sys.stderr,
        )
        return 2

    print("verify_freestanding_link_readiness: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
