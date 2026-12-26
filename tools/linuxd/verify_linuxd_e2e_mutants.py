import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import shlex
import struct
import subprocess
import sys
import tarfile
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[2]
MANIFEST_PATH = ROOT / "stave-toolchain.toml"

sys.path.insert(0, str(ROOT / "tools" / "fs"))
import mkfs_brfs


def load_toolchain():
    with open(MANIFEST_PATH, "rb") as fh:
        data = tomllib.load(fh)
    return data["toolchain"], data["archives"]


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


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def locate_archive(host_os, lima_vm):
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
    return str(archive_path), archive["target"]


def check_hygiene_and_lint():
    r1 = subprocess.run(
        [
            sys.executable,
            str(ROOT / "tools" / "lint_stave.py"),
            "linuxd",
            "net/pkt_parse",
            "net/tcp_sm",
            "drivers/virtio_blk",
            "drivers/virtio_net",
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    assert r1.returncode == 0, f"lint_stave failed:\n{r1.stdout}\n{r1.stderr}"
    r2 = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "ci" / "check_repo_hygiene.py")],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    assert r2.returncode == 0, f"check_repo_hygiene failed:\n{r2.stdout}\n{r2.stderr}"


def parse_elf64_ground_truth(data, pie_base=0):
    assert len(data) >= 64
    magic, cls, endian, ver = struct.unpack_from("<IBBB", data, 0)
    assert magic == 0x464C457F and cls == 2 and endian == 1 and ver == 1
    e_type, e_machine = struct.unpack_from("<HH", data, 16)
    e_entry, e_phoff = struct.unpack_from("<QQ", data, 24)
    e_phentsize, e_phnum = struct.unpack_from("<HH", data, 54)
    assert e_machine == 183
    is_pie = e_type == 3
    bias = pie_base if is_pie else 0
    phdrs = []
    text_lo = 0
    text_hi = 0
    data_lo = 0
    data_hi = 0
    phdr_va = 0
    relro_lo = 0
    relro_hi = 0
    has_interp = False
    has_tls = False
    tls_off = 0
    tls_filesz = 0
    tls_memsz = 0
    tls_align = 16
    dyn_off = 0
    dyn_sz = 0
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = struct.unpack_from("<IIQQQQQQ", data, off)
        phdrs.append((p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align))
        if p_type == 3:
            has_interp = True
        elif p_type == 7:
            has_tls = True
            tls_off = p_offset
            tls_filesz = p_filesz
            tls_memsz = p_memsz
            tls_align = max(16, p_align)
        elif p_type == 0x6474E552:
            relro_lo = bias + p_vaddr
            relro_hi = relro_lo + p_memsz
        elif p_type == 2:
            dyn_off = p_offset
            dyn_sz = p_filesz
        elif p_type == 1:
            assert not ((p_flags & 2) and (p_flags & 1))
            va = bias + p_vaddr
            seg_lo = va & ~0xFFF
            seg_hi = (va + p_memsz + 0xFFF) & ~0xFFF
            if p_offset <= e_phoff < p_offset + p_filesz:
                phdr_va = va + (e_phoff - p_offset)
            if p_flags & 1:
                text_lo = seg_lo if text_lo == 0 else min(text_lo, seg_lo)
                text_hi = max(text_hi, seg_hi)
            elif p_flags & 2:
                data_lo = seg_lo if data_lo == 0 else min(data_lo, seg_lo)
                data_hi = max(data_hi, seg_hi)

    def vaddr_to_off(va):
        for p_type, _, p_offset, p_vaddr, p_filesz, _, _ in phdrs:
            if p_type == 1 and p_vaddr <= va < p_vaddr + p_filesz:
                return p_offset + (va - p_vaddr)
        return None

    rela_va = 0
    rela_sz = 0
    rela_ent = 24
    if dyn_sz > 0:
        for pos in range(dyn_off, dyn_off + dyn_sz - 15, 16):
            d_tag, d_val = struct.unpack_from("<QQ", data, pos)
            if d_tag == 0:
                break
            elif d_tag == 7:
                rela_va = d_val
            elif d_tag == 8:
                rela_sz = d_val
            elif d_tag == 9:
                rela_ent = d_val

    relocs = []
    if rela_va != 0 and rela_sz != 0:
        roff = vaddr_to_off(rela_va)
        assert roff is not None
        for idx in range(rela_sz // rela_ent):
            r_offset, r_info, r_addend = struct.unpack_from("<QQq", data, roff + idx * rela_ent)
            r_type = r_info & 0xFFFFFFFF
            if r_type == 1027:
                relocs.append((bias + r_offset, bias + r_addend))

    return {
        "is_pie": is_pie,
        "load_bias": bias,
        "entry_pc": bias + e_entry,
        "phdr_va": phdr_va,
        "phent": e_phentsize,
        "phnum": e_phnum,
        "text_start": text_lo,
        "text_end": text_hi,
        "data_start": data_lo,
        "data_end": data_hi,
        "relro_start": relro_lo,
        "relro_end": relro_hi,
        "has_interp": has_interp,
        "has_tls": has_tls,
        "tls_off": tls_off,
        "tls_filesz": tls_filesz,
        "tls_memsz": tls_memsz,
        "tls_align": tls_align,
        "relocs": relocs,
        "phdrs": phdrs,
    }


def render_test_c_exec():
    return "\n".join([
        "#include <stdint.h>",
        "__thread uint64_t tls_magic = 0x123456789ABCDEF0ULL;",
        "static uint64_t data_magic = 0xCAFEBABE11223344ULL;",
        "const uint64_t ro_magic = 0x0F1E2D3C4B5A6978ULL;",
        "uint64_t helper(void) { return data_magic + ro_magic + tls_magic; }",
        "void _start(void) {",
        "    uint64_t r = helper();",
        "    register long x0 __asm__(\"x0\") = (long)(r & 0x7f);",
        "    register long x8 __asm__(\"x8\") = 93;",
        "    __asm__ volatile(\"svc #0\" :: \"r\"(x0), \"r\"(x8));",
        "    __builtin_unreachable();",
        "}",
        "",
    ])


def render_test_c_pie():
    return "\n".join([
        "#include <stdint.h>",
        "__thread uint64_t tls_magic = 0xAABBCCDDEEFF0011ULL;",
        "uint64_t helper_fn(void) { return tls_magic ^ 0x55ULL; }",
        "uint64_t (* volatile fp_reloc)(void) = helper_fn;",
        "void _start(void) {",
        "    uint64_t r = fp_reloc();",
        "    register long x0 __asm__(\"x0\") = (long)(r & 0x7f);",
        "    register long x8 __asm__(\"x8\") = 93;",
        "    __asm__ volatile(\"svc #0\" :: \"r\"(x0), \"r\"(x8));",
        "    __builtin_unreachable();",
        "}",
        "",
    ])


def render_test_c_interp():
    return "\n".join([
        "void _start(void) {",
        "    register long x0 __asm__(\"x0\") = 0;",
        "    register long x8 __asm__(\"x8\") = 93;",
        "    __asm__ volatile(\"svc #0\" :: \"r\"(x0), \"r\"(x8));",
        "    __builtin_unreachable();",
        "}",
        "",
    ])


def build_crafted_exec_wrap_elf():
    buf = bytearray(0x2000)
    struct.pack_into("<IBBBB8s", buf, 0, 0x464C457F, 2, 1, 1, 0, b"\x00" * 8)
    struct.pack_into("<HHIQQQIHHHHHH", buf, 16, 2, 183, 1, 0x400000, 64, 0, 0, 64, 56, 1, 64, 0, 0)
    struct.pack_into("<IIQQQQQQ", buf, 64, 1, 5, 0x1000, 0xFFFFFFFFFFFFF000, 0xFFFFFFFFFFFFF000, 0x1000, 0x2000, 0x1000)
    return bytes(buf)


def build_crafted_pie_elf(rela_into_text=False, relro_vaddr=0, relro_memsz=0):
    phdrs = [
        (1, 5, 0x0000, 0x0000, 0x2000, 0x2000, 0x1000),
        (1, 6, 0x2000, 0x2000, 0x1000, 0x1000, 0x1000),
    ]
    if rela_into_text:
        phdrs.append((2, 6, 0x2000, 0x2000, 64, 64, 8))
    if relro_memsz > 0:
        phdrs.append((0x6474E552, 4, 0x2000, relro_vaddr, relro_memsz, relro_memsz, 1))
    buf = bytearray(0x3000)
    struct.pack_into("<IBBBB8s", buf, 0, 0x464C457F, 2, 1, 1, 0, b"\x00" * 8)
    struct.pack_into("<HHIQQQIHHHHHH", buf, 16, 3, 183, 1, 0x1000, 64, 0, 0, 64, 56, len(phdrs), 64, 0, 0)
    for i, (pt, pf, po, pv, pfs, pms, pa) in enumerate(phdrs):
        struct.pack_into("<IIQQQQQQ", buf, 64 + i * 56, pt, pf, po, pv, pv, pfs, pms, pa)
    if rela_into_text:
        struct.pack_into("<QQ", buf, 0x2000, 7, 0x2100)
        struct.pack_into("<QQ", buf, 0x2010, 8, 24)
        struct.pack_into("<QQ", buf, 0x2020, 9, 24)
        struct.pack_into("<QQ", buf, 0x2030, 0, 0)
        struct.pack_into("<QQq", buf, 0x2100, 0x1010, 1027, 0x1122334455667788)
    return bytes(buf)


def build_crafted_r7_elf(kind):
    if kind == "gnu_stack_x":
        phdrs = [
            (1, 5, 0x0000, 0x0000, 0x1000, 0x1000, 0x1000),
            (0x6474E551, 7, 0, 0, 0, 0, 16),
        ]
        buf = bytearray(0x2000)
        struct.pack_into("<IBBBB8s", buf, 0, 0x464C457F, 2, 1, 1, 0, b"\x00" * 8)
        struct.pack_into("<HHIQQQIHHHHHH", buf, 16, 3, 183, 1, 0x1000, 64, 0, 0, 64, 56, len(phdrs), 64, 0, 0)
        for i, (pt, pf, po, pv, pfs, pms, pa) in enumerate(phdrs):
            struct.pack_into("<IIQQQQQQ", buf, 64 + i * 56, pt, pf, po, pv, pv, pfs, pms, pa)
        return bytes(buf)
    if kind == "many_loads":
        phdrs = [(1, 4, 0x1000, 0x1000 + i * 0x1000, 0x100, 0x100, 0x1000) for i in range(17)]
        buf = bytearray(0x2000)
        struct.pack_into("<IBBBB8s", buf, 0, 0x464C457F, 2, 1, 1, 0, b"\x00" * 8)
        struct.pack_into("<HHIQQQIHHHHHH", buf, 16, 3, 183, 1, 0x1000, 64, 0, 0, 64, 56, len(phdrs), 64, 0, 0)
        for i, (pt, pf, po, pv, pfs, pms, pa) in enumerate(phdrs):
            struct.pack_into("<IIQQQQQQ", buf, 64 + i * 56, pt, pf, po, pv, pv, pfs, pms, pa)
        return bytes(buf)
    if kind == "dt_relr":
        phdrs = [
            (1, 5, 0x0000, 0x0000, 0x1000, 0x1000, 0x1000),
            (1, 6, 0x1000, 0x1000, 0x1000, 0x1000, 0x1000),
            (2, 6, 0x1000, 0x1000, 48, 48, 8),
        ]
        buf = bytearray(0x2000)
        struct.pack_into("<IBBBB8s", buf, 0, 0x464C457F, 2, 1, 1, 0, b"\x00" * 8)
        struct.pack_into("<HHIQQQIHHHHHH", buf, 16, 3, 183, 1, 0x0000, 64, 0, 0, 64, 56, len(phdrs), 64, 0, 0)
        for i, (pt, pf, po, pv, pfs, pms, pa) in enumerate(phdrs):
            struct.pack_into("<IIQQQQQQ", buf, 64 + i * 56, pt, pf, po, pv, pv, pfs, pms, pa)
        struct.pack_into("<QQ", buf, 0x1000, 36, 0x1100)
        struct.pack_into("<QQ", buf, 0x1010, 35, 8)
        struct.pack_into("<QQ", buf, 0x1020, 0, 0)
        return bytes(buf)
    phdrs = [
        (1, 5, 0x0000, 0x0000, 0x2000, 0x2000, 0x1000),
        (1, 6, 0x2000, 0x2000, 0x1000, 0x1000, 0x1000),
        (2, 6, 0x2000, 0x2000, 64, 64, 8),
    ]
    buf = bytearray(0x3000)
    struct.pack_into("<IBBBB8s", buf, 0, 0x464C457F, 2, 1, 1, 0, b"\x00" * 8)
    struct.pack_into("<HHIQQQIHHHHHH", buf, 16, 3, 183, 1, 0x1000, 64, 0, 0, 64, 56, len(phdrs), 64, 0, 0)
    for i, (pt, pf, po, pv, pfs, pms, pa) in enumerate(phdrs):
        struct.pack_into("<IIQQQQQQ", buf, 64 + i * 56, pt, pf, po, pv, pv, pfs, pms, pa)
    struct.pack_into("<QQ", buf, 0x2000, 7, 0x2100)
    struct.pack_into("<QQ", buf, 0x2010, 8, 24)
    struct.pack_into("<QQ", buf, 0x2020, 9, 24)
    struct.pack_into("<QQ", buf, 0x2030, 0, 0)
    struct.pack_into("<QQq", buf, 0x2100, 0x2080, 1030, 0)
    return bytes(buf)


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


def render_oracle_toml():
    return "\n".join([
        'name = "linuxd_oracle"',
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
        'brace_shell = { path = "../shell/brace_shell" }',
        'brace_ui = { path = "../ui/brace_ui" }',
        'ramfb = { path = "../mobile/ramfb" }',
        "",
    ])


def render_oracle_stv(exec_gt, pie_gt, interp_gt, brfs_sectors):
    assert len(pie_gt["relocs"]) >= 1
    reloc_target_va, reloc_expected_val = pie_gt["relocs"][0]
    exec_text_ph = [p for p in exec_gt["phdrs"] if p[0] == 1 and (p[1] & 1) != 0][0]
    exec_text_va = exec_text_ph[3]
    exec_text_off = exec_text_ph[2]
    pie_relro_page = pie_gt["relro_start"] & ~0xFFF

    lines = [
        "import linuxd.daemon;",
        "import linuxd.sys_dispatch;",
        "import linuxd.signal;",
        "import linuxd.elf_loader;",
        "import linuxd.dyn_reloc;",
        "import linuxd.vma_fork;",
        "import linuxd.nr;",
        "import linuxd.socket_pty;",
        "import linuxd.epoll_pipe;",
        "import kernel_core.vmsa;",
        "import brace_shell;",
        "import brace_shell.wl_shm;",
        "import brace_shell.compositor_blit;",
        "import brace_ui.wayland_wire;",
        "import brace_ui.ring_proto;",
        "import cap_vfs;",
        "import ramfb;",
        "import tcp_sm;",
        "import std.io;",
        "import std.vec;",
        "",
        "fn write_u32_le_buf(buf: &mut [u8], off: usize, v: u32) {",
        "    buf[off] = (v & 0xFFu32) as% u8;",
        "    buf[off + 1usize] = ((v >> 8u32) & 0xFFu32) as% u8;",
        "    buf[off + 2usize] = ((v >> 16u32) & 0xFFu32) as% u8;",
        "    buf[off + 3usize] = ((v >> 24u32) & 0xFFu32) as% u8;",
        "}",
        "",
        "fn write_u64_le_buf(buf: &mut [u8], off: usize, v: u64) {",
        "    buf[off] = (v & 0xFFu64) as% u8;",
        "    buf[off + 1usize] = ((v >> 8u64) & 0xFFu64) as% u8;",
        "    buf[off + 2usize] = ((v >> 16u64) & 0xFFu64) as% u8;",
        "    buf[off + 3usize] = ((v >> 24u64) & 0xFFu64) as% u8;",
        "    buf[off + 4usize] = ((v >> 32u64) & 0xFFu64) as% u8;",
        "    buf[off + 5usize] = ((v >> 40u64) & 0xFFu64) as% u8;",
        "    buf[off + 6usize] = ((v >> 48u64) & 0xFFu64) as% u8;",
        "    buf[off + 7usize] = ((v >> 56u64) & 0xFFu64) as% u8;",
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
        "    for i in 0usize..raw_len {",
        "        out[16usize + i] = iface[i];",
        "    }",
        "    out[16usize + raw_len] = 0u8;",
        "    for p in 0usize..pad {",
        "        out[16usize + slen + p] = 0u8;",
        "    }",
        "    write_u32_le_buf(out, 16usize + slen + pad, ver);",
        "    write_u32_le_buf(out, 20usize + slen + pad, new_id);",
        "    return tot;",
        "}",
        "",
        "fn test_elf_differential(exec_elf: &[u8], pie_elf: &[u8], interp_elf: &[u8], phys_ram: &mut [u8]) -> i32 {",
        "    let mut rt = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt, phys_ram, 0x4000_0000usize) {",
        "        return 10i32;",
        "    }",
        "    let Result.Ok((e_img, _erelocs)) = daemon.dispatch_load_elf(&mut rt, 0usize, exec_elf, phys_ram, 0u64, 0x500000u64) else {",
        "        return 11i32;",
        "    };",
        f"    if e_img.entry_pc != {exec_gt['entry_pc']}u64 || e_img.text_start != {exec_gt['text_start']}u64 || e_img.text_end != {exec_gt['text_end']}u64 {{",
        "        return 12i32;",
        "    }",
        f"    if e_img.data_start != {exec_gt['data_start']}u64 || e_img.data_end != {exec_gt['data_end']}u64 || !e_img.tls.present {{",
        "        return 13i32;",
        "    }",
        "    let mut text_sample: [u8; 8] = [0u8; 8];",
        f"    if !daemon.vma_read_user_bytes(&rt, 0usize, phys_ram, {exec_text_va}u64, &mut text_sample) {{",
        "        return 14i32;",
        "    }",
        "    for i in 0usize..8usize {",
        f"        if text_sample[i] != exec_elf[{exec_text_off}usize + i] {{",
        "            return 15i32;",
        "        }",
        "    }",
        "    let Option.Some(pslot_e) = daemon.elf_get_proc_slot(&rt, 0usize) else {",
        "        return 16i32;",
        "    };",
        f"    let Option.Some(tx_pte) = vmsa.lookup_el0_leaf_pte(&pslot_e.pt, &rt.phys_pool, {exec_gt['text_start']}u64) else {{",
        "        return 17i32;",
        "    };",
        "    if !vmsa.verify_el0_leaf_pte(tx_pte) || (tx_pte & vmsa.PTE_UXN) != 0u64 || (tx_pte & vmsa.PTE_PXN) == 0u64 {",
        "        return 18i32;",
        "    }",
        "",
        "    let mut rt2 = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt2, phys_ram, 0x4000_0000usize) {",
        "        return 20i32;",
        "    }",
        "    let Result.Ok((p_img, p_rels)) = daemon.dispatch_load_elf(&mut rt2, 0usize, pie_elf, phys_ram, 0x0000_0000_0040_0000u64, 0x0000_0000_0050_0000u64) else {",
        "        return 21i32;",
        "    };",
        f"    if p_img.entry_pc != {pie_gt['entry_pc']}u64 || p_img.phdr_va != {pie_gt['phdr_va']}u64 || !p_img.has_interp || p_rels == 0usize {{",
        "        return 22i32;",
        "    }",
        f"    let Option.Some(reloc_val) = daemon.vma_read_user_u64(&rt2, 0usize, phys_ram, {reloc_target_va}u64) else {{",
        "        return 23i32;",
        "    };",
        f"    if reloc_val != {reloc_expected_val}u64 {{",
        "        return 24i32;",
        "    }",
        "    let mut tls_word: [u8; 8] = [0u8; 8];",
        "    if !daemon.vma_read_user_bytes(&rt2, 0usize, phys_ram, 0x0000_0000_0050_0000u64 + p_img.tls.tcb_size, &mut tls_word) {",
        "        return 25i32;",
        "    }",
        "    for i in 0usize..8usize {",
        f"        if tls_word[i] != pie_elf[{pie_gt['tls_off']}usize + i] {{",
        "            return 26i32;",
        "        }",
        "    }",
        "    let Option.Some(pslot_p) = daemon.elf_get_proc_slot(&rt2, 0usize) else {",
        "        return 27i32;",
        "    };",
        f"    let Option.Some(relro_pte) = vmsa.lookup_el0_leaf_pte(&pslot_p.pt, &rt2.phys_pool, {pie_relro_page}u64) else {{",
        "        return 28i32;",
        "    };",
        "    if !vmsa.verify_el0_leaf_pte(relro_pte) || (relro_pte & vmsa.PTE_UXN) == 0u64 || ((relro_pte >> 6u64) & 3u64) != (vmsa.PTE_AP_USER_RO as u64) {",
        "        return 29i32;",
        "    }",
        "",
        "    let mut rt3 = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt3, phys_ram, 0x4000_0000usize) {",
        "        return 30i32;",
        "    }",
        "    let Result.Ok((dplan, drels)) = daemon.dispatch_load_dual_elf(&mut rt3, 0usize, pie_elf, interp_elf, phys_ram, 0x0000_0000_0040_0000u64, dyn_reloc.DEFAULT_INTERP_BASE, 0x0000_0000_0050_0000u64) else {",
        "        return 31i32;",
        "    };",
        f"    if dplan.interp_entry_pc != {interp_gt['entry_pc']}u64 || dplan.at_base != dyn_reloc.DEFAULT_INTERP_BASE || drels == 0usize {{",
        "        return 32i32;",
        "    }",
        "",
        "    if daemon.vma_mmap_backed(&mut rt2, 0x600000u64, 4096u64, vma_fork.PROT_WRITE | vma_fork.PROT_EXEC, vma_fork.MAP_PRIVATE | vma_fork.MAP_ANONYMOUS, vma_fork.VmaKind.Anonymous, 0u64, 0u64) >= 0isize {",
        "        return 33i32;",
        "    }",
        "    let rw_va = daemon.vma_mmap_backed(&mut rt2, 0x600000u64, 4096u64, vma_fork.PROT_READ | vma_fork.PROT_WRITE, vma_fork.MAP_PRIVATE | vma_fork.MAP_ANONYMOUS, vma_fork.VmaKind.Anonymous, 0u64, 0u64);",
        "    if rw_va < 0isize {",
        "        return 34i32;",
        "    }",
        "    if daemon.vma_mprotect_backed(&mut rt2, rw_va as% u64, 4096u64, vma_fork.PROT_WRITE | vma_fork.PROT_EXEC) >= 0isize {",
        "        return 35i32;",
        "    }",
        "    let mut bad_wx: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(exec_elf.len());",
        "    bad_wx.extend_from_slice(exec_elf);",
        "    let bad_wx_sl: &mut [u8] = bad_wx.as_mut_slice();",
        "    bad_wx_sl[68] = 7u8;",
        "    match elf_loader.plan_image(bad_wx_sl, 0u64, 0u64, elf_loader.DEFAULT_VDSO_BASE, elf_loader.DEFAULT_SHARED_LIB_BASE, 0x500000u64) {",
        "        Result.Err(elf_loader.ElfError.SegmentOverlapOrWx) => {}",
        "        _ => { return 36i32; }",
        "    }",
        "    match daemon.dispatch_load_elf(&mut rt2, 0usize, bad_wx_sl, phys_ram, 0u64, 0x500000u64) {",
        "        Result.Err(e) => { if e != -nr.EACCES { return 36i32; } }",
        "        Result.Ok(_) => { return 36i32; }",
        "    }",
        "    let mut bad_magic: [u8; 64] = [0u8; 64];",
        "    match daemon.dispatch_load_elf(&mut rt2, 0usize, &bad_magic, phys_ram, 0u64, 0x500000u64) {",
        "        Result.Ok(_) => { return 37i32; }",
        "        Result.Err(_) => {}",
        "    }",
        "    return 0i32;",
        "}",
        "",
        "fn test_vfs_threads_net_wayland(disk_img: &mut [u8], phys_ram: &mut [u8]) -> i32 {",
        "    let mut rt = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt, phys_ram, 0x4000_0000usize) {",
        "        return 40i32;",
        "    }",
        f"    if daemon.dispatch_brfs_mount(&mut rt, disk_img, {brfs_sectors}u64) != 0isize {{",
        "        return 41i32;",
        "    }",
        "    let ro_fd = daemon.dispatch_vfs_openat(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/bin/app.elf\", nr.O_RDONLY, 0u32) as% i32;",
        "    if ro_fd < 0i32 {",
        "        return 42i32;",
        "    }",
        "    let mut hdr4: [u8; 4] = [0u8; 4];",
        "    if daemon.dispatch_vfs_pread64(&mut rt, disk_img, ro_fd, 0u64, &mut hdr4) != 4isize {",
        "        return 43i32;",
        "    }",
        "    if hdr4[0] != 0x7Fu8 || hdr4[1] != 69u8 || hdr4[2] != 76u8 || hdr4[3] != 70u8 {",
        "        return 44i32;",
        "    }",
        "    let mut st_buf: [u8; 128] = [0u8; 128];",
        "    if daemon.dispatch_vfs_fstat(&rt, ro_fd, &mut st_buf) != 0isize {",
        "        return 45i32;",
        "    }",
        "    let mapped_file_va = daemon.dispatch_vfs_mmap_private(&mut rt, disk_img, phys_ram, ro_fd, 0u64, 0x700000u64, 4096u64, vma_fork.PROT_READ);",
        "    if mapped_file_va < 0isize {",
        "        return 46i32;",
        "    }",
        "    let mut m4: [u8; 4] = [0u8; 4];",
        "    if !daemon.vma_read_user_bytes(&rt, 0usize, phys_ram, mapped_file_va as% u64, &mut m4) || m4[0] != 0x7Fu8 || m4[1] != 69u8 {",
        "        return 47i32;",
        "    }",
        "    let _ = daemon.dispatch_close_fd(&mut rt, ro_fd);",
        "",
        "    if daemon.dispatch_vfs_openat(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/bin/app.elf\", nr.O_RDWR, 0u32) >= 0isize {",
        "        return 48i32;",
        "    }",
        "    if daemon.dispatch_vfs_openat(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/evil\", nr.O_CREAT | nr.O_WRONLY, 420u32) >= 0isize {",
        "        return 49i32;",
        "    }",
        "    if daemon.dispatch_vfs_mkdirat(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/bad\", 493u32) >= 0isize {",
        "        return 50i32;",
        "    }",
        "    if daemon.dispatch_vfs_unlinkat(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/bin/app.elf\", 0u32) >= 0isize {",
        "        return 51i32;",
        "    }",
        "    if daemon.dispatch_vfs_renameat2(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/bin/app.elf\", nr.AT_FDCWD, b\"/data/stolen\") >= 0isize {",
        "        return 52i32;",
        "    }",
        "    if daemon.dispatch_vfs_openat(&mut rt, disk_img, nr.AT_FDCWD, b\"/usr/../data/config.txt\", nr.O_RDONLY, 0u32) >= 0isize {",
        "        return 53i32;",
        "    }",
        "",
        "    let dir_fd = daemon.dispatch_vfs_openat(&mut rt, disk_img, nr.AT_FDCWD, b\"/data\", nr.O_RDONLY, 0u32) as% i32;",
        "    if dir_fd < 0i32 {",
        "        return 54i32;",
        "    }",
        "    let mut dents_buf: [u8; 256] = [0u8; 256];",
        "    if daemon.dispatch_vfs_getdents64(&mut rt, disk_img, dir_fd, &mut dents_buf) <= 0isize {",
        "        return 55i32;",
        "    }",
        "    let _ = daemon.dispatch_close_fd(&mut rt, dir_fd);",
        "    if daemon.dispatch_vfs_mkdirat(&mut rt, disk_img, nr.AT_FDCWD, b\"/data/tmpd\", 493u32) != 0isize {",
        "        return 56i32;",
        "    }",
        "    let rw_fd = daemon.dispatch_vfs_openat(&mut rt, disk_img, nr.AT_FDCWD, b\"/data/tmpd/note.txt\", nr.O_CREAT | nr.O_RDWR, 420u32) as% i32;",
        "    if rw_fd < 0i32 {",
        "        return 57i32;",
        "    }",
        "    if daemon.dispatch_vfs_write(&mut rt, disk_img, rw_fd, b\"brfs-ok\") != 7isize {",
        "        return 58i32;",
        "    }",
        "    let _ = daemon.dispatch_close_fd(&mut rt, rw_fd);",
        "    if daemon.dispatch_vfs_renameat2(&mut rt, disk_img, nr.AT_FDCWD, b\"/data/tmpd/note.txt\", nr.AT_FDCWD, b\"/data/tmpd/note2.txt\") != 0isize {",
        "        return 59i32;",
        "    }",
        "    let r2_fd = daemon.dispatch_vfs_openat(&mut rt, disk_img, nr.AT_FDCWD, b\"/data/tmpd/note2.txt\", nr.O_RDONLY, 0u32) as% i32;",
        "    let mut rbuf: [u8; 16] = [0u8; 16];",
        "    if r2_fd < 0i32 || daemon.dispatch_vfs_read(&mut rt, disk_img, r2_fd, &mut rbuf) != 7isize || rbuf[0] != 98u8 || rbuf[6] != 107u8 {",
        "        return 60i32;",
        "    }",
        "    let _ = daemon.dispatch_close_fd(&mut rt, r2_fd);",
        "    if daemon.dispatch_vfs_unlinkat(&mut rt, disk_img, nr.AT_FDCWD, b\"/data/tmpd/note2.txt\", 0u32) != 0isize {",
        "        return 61i32;",
        "    }",
        "    if daemon.dispatch_vfs_unlinkat(&mut rt, disk_img, nr.AT_FDCWD, b\"/data/tmpd\", nr.AT_REMOVEDIR) != 0isize {",
        "        return 62i32;",
        "    }",
        "    if rt.blk_sector_reads == 0u64 || rt.blk_sector_writes == 0u64 {",
        "        return 63i32;",
        "    }",
        "",
        "    let ctid = daemon.dispatch_clone_thread(&mut rt, vma_fork.CLONE_THREAD | vma_fork.CLONE_VM | vma_fork.CLONE_SIGHAND | vma_fork.CLONE_SETTLS, 0x800000u64, 4096u64, 0x501000u64, 0u64, 0u64);",
        "    if ctid <= 0isize {",
        "        return 64i32;",
        "    }",
        "    if daemon.dispatch_futex_op(&mut rt, 0x440000u64, vma_fork.FUTEX_WAIT, 1u32, 1u32, 1000u64) != 0isize {",
        "        return 65i32;",
        "    }",
        "    if daemon.dispatch_futex_op(&mut rt, 0x440000u64, vma_fork.FUTEX_WAKE, 1u32, 0u32, 2000u64) != 1isize {",
        "        return 66i32;",
        "    }",
        "",
        "    let udp_srv = daemon.dispatch_socket_create(&mut rt, nr.AF_INET, socket_pty.SOCK_DGRAM, nr.IPPROTO_UDP) as% i32;",
        "    let udp_cli = daemon.dispatch_socket_create(&mut rt, nr.AF_INET, socket_pty.SOCK_DGRAM, nr.IPPROTO_UDP) as% i32;",
        "    if udp_srv < 0i32 || udp_cli < 0i32 {",
        "        return 70i32;",
        "    }",
        "    if daemon.dispatch_socket_bind(&mut rt, udp_srv, daemon.DEFAULT_LOCAL_IP, 5555u16) != 0isize {",
        "        return 71i32;",
        "    }",
        "    let mut pkt_u: [u8; 256] = [0u8; 256];",
        "    let mut pkt_rep: [u8; 256] = [0u8; 256];",
        "    let u_len = daemon.dispatch_socket_sendto(&mut rt, udp_cli, b\"hello-udp\", daemon.DEFAULT_LOCAL_IP, 5555u16, &mut pkt_u);",
        "    if u_len <= 0isize {",
        "        return 72i32;",
        "    }",
        "    let Result.Ok(_) = daemon.dispatch_socket_rx_virtio_pkt(&mut rt, &pkt_u[0usize..(u_len as% usize)], &mut pkt_rep) else {",
        "        return 73i32;",
        "    };",
        "    let mut urx: [u8; 32] = [0u8; 32];",
        "    let Result.Ok((un, _uip, _uport)) = daemon.dispatch_socket_recvfrom(&mut rt, udp_srv, &mut urx) else {",
        "        return 74i32;",
        "    };",
        "    if un != 9usize || urx[0] != 104u8 || urx[8] != 112u8 {",
        "        return 75i32;",
        "    }",
        "",
        "    let tcp_srv = daemon.dispatch_socket_create(&mut rt, nr.AF_INET, socket_pty.SOCK_STREAM, nr.IPPROTO_TCP) as% i32;",
        "    let tcp_cli = daemon.dispatch_socket_create(&mut rt, nr.AF_INET, socket_pty.SOCK_STREAM, nr.IPPROTO_TCP) as% i32;",
        "    if tcp_srv < 0i32 || tcp_cli < 0i32 {",
        "        return 80i32;",
        "    }",
        "    let _ = daemon.dispatch_socket_setsockopt(&mut rt, tcp_srv, socket_pty.SOL_SOCKET, nr.SO_REUSEADDR, 1u32);",
        "    let _ = daemon.dispatch_socket_setsockopt(&mut rt, tcp_cli, nr.SOL_TCP, nr.TCP_NODELAY, 1u32);",
        "    if daemon.dispatch_socket_bind(&mut rt, tcp_srv, daemon.DEFAULT_LOCAL_IP, 8080u16) != 0isize {",
        "        return 81i32;",
        "    }",
        "    if daemon.dispatch_socket_listen(&mut rt, tcp_srv, 4i32) != 0isize {",
        "        return 82i32;",
        "    }",
        "    let mut pkt_syn: [u8; 256] = [0u8; 256];",
        "    let syn_len = daemon.dispatch_socket_connect(&mut rt, tcp_cli, daemon.DEFAULT_LOCAL_IP, 8080u16, daemon.DEFAULT_LOCAL_MAC, &mut pkt_syn);",
        "    if syn_len <= 0isize {",
        "        return 83i32;",
        "    }",
        "    let mut pkt_synack: [u8; 256] = [0u8; 256];",
        "    let Result.Ok(sa_len) = daemon.dispatch_socket_rx_virtio_pkt(&mut rt, &pkt_syn[0usize..(syn_len as% usize)], &mut pkt_synack) else {",
        "        return 84i32;",
        "    };",
        "    let mut pkt_ack: [u8; 256] = [0u8; 256];",
        "    let Result.Ok(ack_len) = daemon.dispatch_socket_rx_virtio_pkt(&mut rt, &pkt_synack[0usize..sa_len], &mut pkt_ack) else {",
        "        return 85i32;",
        "    };",
        "    let Result.Ok(_) = daemon.dispatch_socket_rx_virtio_pkt(&mut rt, &pkt_ack[0usize..ack_len], &mut pkt_rep) else {",
        "        return 86i32;",
        "    };",
        "    let Result.Ok((acc_fd, _pip, _pport)) = daemon.dispatch_socket_accept(&mut rt, tcp_srv) else {",
        "        return 87i32;",
        "    };",
        "    let mut pkt_data: [u8; 256] = [0u8; 256];",
        "    let d_len = daemon.dispatch_socket_sendto(&mut rt, tcp_cli, b\"TCP-PING\", 0u32, 0u16, &mut pkt_data);",
        "    if d_len <= 0isize {",
        "        return 88i32;",
        "    }",
        "    let Result.Ok(_) = daemon.dispatch_socket_rx_virtio_pkt(&mut rt, &pkt_data[0usize..(d_len as% usize)], &mut pkt_rep) else {",
        "        return 89i32;",
        "    };",
        "    let mut trx: [u8; 32] = [0u8; 32];",
        "    let Result.Ok((tn, _tip, _tport)) = daemon.dispatch_socket_recvfrom(&mut rt, acc_fd, &mut trx) else {",
        "        return 90i32;",
        "    };",
        "    if tn != 8usize || trx[0] != 84u8 || trx[7] != 71u8 {",
        "        return 91i32;",
        "    }",
        "",
        "    let mut pair: [i32; 2] = [0i32; 2];",
        "    if daemon.dispatch_socketpair_unix_rt(&mut rt, socket_pty.AF_UNIX, socket_pty.SOCK_STREAM, 0u32, &mut pair) != 0isize {",
        "        return 100i32;",
        "    }",
        "    let mfd_no_grant = daemon.dispatch_memfd_create_with_arena(&mut rt, 0u32, 256usize, false) as% i32;",
        "    if mfd_no_grant < 0i32 {",
        "        return 101i32;",
        "    }",
        "    if daemon.dispatch_scm_rights_sendmsg(&mut rt, pair[0], b\"leak\", mfd_no_grant, socket_pty.RIGHT_READ, 2u32) != -nr.EACCES {",
        "        return 102i32;",
        "    }",
        "    let mfd = daemon.dispatch_memfd_create_with_arena(&mut rt, 0u32, 4096usize, true) as% i32;",
        "    if mfd < 0i32 {",
        "        return 103i32;",
        "    }",
        "    let mut pool_arena: [u32; 2048] = [0u32; 2048];",
        "    let mut fb_pixels: [u32; 4096] = [0u32; 4096];",
        "    let app_px: [u32; 64] = [0x00112233u32; 64];",
        "    if daemon.dispatch_memfd_write_pixels(&rt, mfd, &app_px, &mut pool_arena) <= 0isize {",
        "        return 104i32;",
        "    }",
        "    let mut msg_buf: [u8; 256] = [0u8; 256];",
        "    let mut moff: usize = 0usize;",
        "    moff = moff + build_wl_req_u32_1(wayland_wire.WL_DISPLAY_ID, wayland_wire.WL_DISPLAY_GET_REGISTRY, 2u32, &mut msg_buf[moff..256usize]);",
        "    moff = moff + build_wl_registry_bind(2u32, wl_shm.GLOBAL_NAME_WL_COMPOSITOR, b\"wl_compositor\", 4u32, 3u32, &mut msg_buf[moff..256usize]);",
        "    moff = moff + build_wl_registry_bind(2u32, wl_shm.GLOBAL_NAME_WL_SHM, b\"wl_shm\", 1u32, 4u32, &mut msg_buf[moff..256usize]);",
        "    moff = moff + build_wl_req_u32_1(3u32, wayland_wire.WL_COMPOSITOR_CREATE_SURFACE, 5u32, &mut msg_buf[moff..256usize]);",
        "    let _ = wayland_wire.encode_wl_header(&mut msg_buf[moff..256usize], wayland_wire.WlHeader.{ object_id: 4u32, size_bytes: 16u16, opcode: wayland_wire.WL_SHM_CREATE_POOL });",
        "    write_u32_le_buf(&mut msg_buf, moff + 8usize, 6u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 12usize, 4096u32);",
        "    moff = moff + 16usize;",
        "    let _ = wayland_wire.encode_wl_header(&mut msg_buf[moff..256usize], wayland_wire.WlHeader.{ object_id: 6u32, size_bytes: 32u16, opcode: wayland_wire.WL_SHM_POOL_CREATE_BUFFER });",
        "    write_u32_le_buf(&mut msg_buf, moff + 8usize, 7u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 12usize, 0u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 16usize, 8u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 20usize, 8u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 24usize, 32u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 28usize, wl_shm.WL_SHM_FORMAT_XRGB8888);",
        "    moff = moff + 32usize;",
        "    let _ = wayland_wire.encode_wl_header(&mut msg_buf[moff..256usize], wayland_wire.WlHeader.{ object_id: 5u32, size_bytes: 20u16, opcode: wayland_wire.WL_SURFACE_ATTACH });",
        "    write_u32_le_buf(&mut msg_buf, moff + 8usize, 7u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 12usize, 0u32);",
        "    write_u32_le_buf(&mut msg_buf, moff + 16usize, 0u32);",
        "    moff = moff + 20usize;",
        "    let _ = wayland_wire.encode_wl_header(&mut msg_buf[moff..256usize], wayland_wire.WlHeader.{ object_id: 5u32, size_bytes: 8u16, opcode: wayland_wire.WL_SURFACE_COMMIT });",
        "    moff = moff + 8usize;",
        "    if daemon.dispatch_scm_rights_sendmsg(&mut rt, pair[0], &msg_buf[0usize..moff], mfd, socket_pty.RIGHT_READ, 1u32) <= 0isize {",
        "        return 105i32;",
        "    }",
        "    let fb_info = ramfb.SimpleFbInfo.{ phys_base: 0x5000_0000u64, fb_bytes: 16384usize, width: 64u32, height: 64u32, stride: 256u32, fourcc: ring_proto.DRM_FORMAT_XRGB8888 };",
        "    let Result.Ok((wres, crep)) = daemon.dispatch_wl_shm_recvmsg_and_composite(&mut rt, pair[1], &pool_arena, 0x8000_0000u64, fb_info, &mut fb_pixels, 8u32, 8u32, brace_shell.Z_APP_SURFACE) else {",
        "        return 106i32;",
        "    };",
        "    if !wres.committed || crep.surfaces_composited != 1u32 || crep.pixels_written != 64u64 {",
        "        return 107i32;",
        "    }",
        "    if fb_pixels[8usize * 64usize + 8usize] != 0x00112233u32 {",
        "        return 108i32;",
        "    }",
        "    return 0i32;",
        "}",
        "",
        "fn test_redteam_wave2(exec_wrap_elf: &[u8], pie_rela_text: &[u8], pie_relro_oob: &[u8], pie_relro_sub: &[u8], disk_img: &mut [u8], phys_ram: &mut [u8]) -> i32 {",
        "    let mut rt_e1 = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt_e1, phys_ram, 0x4000_0000usize) { return 110i32; }",
        "    if daemon.dispatch_load_elf(&mut rt_e1, 0usize, pie_rela_text, phys_ram, 0x0000_0000_0040_0000u64, 0x0000_0000_0050_0000u64).is_ok() { return 111i32; }",
        "",
        "    let mut rt_e2 = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt_e2, phys_ram, 0x4000_0000usize) { return 112i32; }",
        "    if daemon.dispatch_load_elf(&mut rt_e2, 0usize, pie_relro_oob, phys_ram, 0x0000_0000_0040_0000u64, 0x0000_0000_0050_0000u64).is_ok() { return 113i32; }",
        "",
        "    let mut rt_e3 = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt_e3, phys_ram, 0x4000_0000usize) { return 114i32; }",
        "    if daemon.dispatch_load_elf(&mut rt_e3, 0usize, pie_relro_sub, phys_ram, 0x0000_0000_0040_0000u64, 0x0000_0000_0050_0000u64).is_ok() {",
        "        let Option.Some(ps_sub) = daemon.elf_get_proc_slot(&rt_e3, 0usize) else { return 115i32; };",
        "        let Option.Some(sub_pte) = vmsa.lookup_el0_leaf_pte(&ps_sub.pt, &rt_e3.phys_pool, 0x0000_0000_0040_2000u64) else { return 116i32; };",
        "        if ((sub_pte >> 6u64) & 3u64) != (vmsa.PTE_AP_USER_RO as u64) { return 117i32; }",
        "    }",
        "",
        "    let mut rt_v = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt_v, phys_ram, 0x4000_0000usize) { return 118i32; }",
        f"    if daemon.dispatch_brfs_mount(&mut rt_v, disk_img, {brfs_sectors}u64) != 0isize {{ return 119i32; }}",
        "    let cfg_fd = daemon.dispatch_vfs_openat(&mut rt_v, disk_img, nr.AT_FDCWD, b\"/data/config.txt\", nr.O_RDONLY, 0u32) as% i32;",
        "    if cfg_fd < 0i32 { return 120i32; }",
        "    if daemon.dispatch_vfs_mmap_private(&mut rt_v, disk_img, phys_ram, cfg_fd, 0u64, 0x700000u64, 4096u64, vma_fork.PROT_READ | vma_fork.PROT_EXEC) >= 0isize { return 121i32; }",
        "    let _ = daemon.dispatch_close_fd(&mut rt_v, cfg_fd);",
        "",
        "    if daemon.dispatch_vfs_mkdirat(&mut rt_v, disk_img, nr.AT_FDCWD, b\"/./lib\", 493u32) >= 0isize { return 122i32; }",
        "    if daemon.dispatch_vfs_openat(&mut rt_v, disk_img, nr.AT_FDCWD, b\"/./usr/evil\", nr.O_CREAT | nr.O_WRONLY, 420u32) >= 0isize { return 123i32; }",
        "",
        "    let app_fd = daemon.dispatch_vfs_openat(&mut rt_v, disk_img, nr.AT_FDCWD, b\"/usr/bin/app.elf\", nr.O_RDONLY, 0u32) as% i32;",
        "    if app_fd < 0i32 { return 124i32; }",
        "    let mut pair_rt: [i32; 2] = [0i32; 2];",
        "    if daemon.dispatch_socketpair_unix_rt(&mut rt_v, socket_pty.AF_UNIX, socket_pty.SOCK_STREAM, 0u32, &mut pair_rt) != 0isize { return 125i32; }",
        "    if daemon.dispatch_scm_rights_sendmsg(&mut rt_v, pair_rt[0], b\"hi\", app_fd, socket_pty.RIGHT_READ, 1u32) >= 0isize { return 126i32; }",
        "    let mut pbuf: [u8; 4] = [0u8; 4];",
        "    if daemon.dispatch_vfs_pread64(&mut rt_v, disk_img, app_fd, 0xFFFF_FFFF_FFFF_FFFFu64, &mut pbuf) >= 0isize { return 127i32; }",
        "    let _ = daemon.dispatch_close_fd(&mut rt_v, app_fd);",
        "",
        "    let d_fd = daemon.dispatch_vfs_openat(&mut rt_v, disk_img, nr.AT_FDCWD, b\"/data\", nr.O_RDONLY, 0u32) as% i32;",
        "    if d_fd < 0i32 { return 128i32; }",
        "    let mut small_dents: [u8; 8] = [0u8; 8];",
        "    if daemon.dispatch_vfs_getdents64(&mut rt_v, disk_img, d_fd, &mut small_dents) >= 0isize { return 129i32; }",
        "    let _ = daemon.dispatch_close_fd(&mut rt_v, d_fd);",
        "",
        "    let m1 = daemon.vma_mmap_backed(&mut rt_v, 0x800000u64, 4096u64, vma_fork.PROT_READ | vma_fork.PROT_WRITE, vma_fork.MAP_PRIVATE | vma_fork.MAP_ANONYMOUS, vma_fork.VmaKind.Anonymous, 0u64, 0u64);",
        "    if m1 < 0isize { return 130i32; }",
        "    let m2 = daemon.vma_mmap_backed(&mut rt_v, 0x800000u64, 4096u64, vma_fork.PROT_READ | vma_fork.PROT_WRITE, vma_fork.MAP_PRIVATE | vma_fork.MAP_ANONYMOUS | vma_fork.MAP_FIXED, vma_fork.VmaKind.Anonymous, 0u64, 0u64);",
        "    if m2 < 0isize {",
        "        if daemon.vma_mprotect_backed(&mut rt_v, 0x800000u64, 4096u64, vma_fork.PROT_READ) < 0isize { return 132i32; }",
        "    }",
        "",
        "    let mut rt_e0 = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt_e0, phys_ram, 0x4000_0000usize) { return 133i32; }",
        "    if daemon.dispatch_load_elf(&mut rt_e0, 0usize, exec_wrap_elf, phys_ram, 0u64, 0x500000u64).is_ok() { return 134i32; }",
        "    return 0i32;",
        "}",
        "",
        "fn test_redteam_r7(r7_stack_x: &[u8], r7_many: &[u8], r7_relr: &[u8], r7_tls: &[u8], disk_img: &mut [u8], phys_ram: &mut [u8]) -> i32 {",
        "    let mut rt_r7 = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt_r7, phys_ram, 0x4000_0000usize) { return 200i32; }",
        f"    if daemon.dispatch_brfs_mount(&mut rt_r7, disk_img, {brfs_sectors}u64) != 0isize {{ return 201i32; }}",
        "",
        "    if daemon.dispatch_vfs_openat(&mut rt_r7, disk_img, nr.AT_FDCWD, b\"/etc/passwd\", nr.O_CREAT | nr.O_WRONLY, 420u32) >= 0isize { return 202i32; }",
        "    if daemon.dispatch_vfs_openat(&mut rt_r7, disk_img, nr.AT_FDCWD, b\"/proc/self/maps\", nr.O_CREAT | nr.O_WRONLY, 420u32) >= 0isize { return 203i32; }",
        "    if daemon.dispatch_vfs_openat(&mut rt_r7, disk_img, nr.AT_FDCWD, b\"/data\", nr.O_CREAT | nr.O_WRONLY, 420u32) >= 0isize { return 204i32; }",
        "    let r7_wfd = daemon.dispatch_vfs_openat(&mut rt_r7, disk_img, nr.AT_FDCWD, b\"/data/r7.txt\", nr.O_CREAT | nr.O_WRONLY, 420u32) as% i32;",
        "    if r7_wfd < 0i32 { return 205i32; }",
        "    if daemon.dispatch_vfs_write(&mut rt_r7, disk_img, r7_wfd, b\"abc\") != 3isize { return 206i32; }",
        "    let _ = daemon.dispatch_close_fd(&mut rt_r7, r7_wfd);",
        "    let r7_rofd = daemon.dispatch_vfs_openat(&mut rt_r7, disk_img, nr.AT_FDCWD, b\"/data/r7.txt\", nr.O_RDONLY, 0u32) as% i32;",
        "    if r7_rofd < 0i32 { return 207i32; }",
        "    if daemon.dispatch_vfs_write(&mut rt_r7, disk_img, r7_rofd, b\"x\") >= 0isize { return 208i32; }",
        "    let _ = daemon.dispatch_close_fd(&mut rt_r7, r7_rofd);",
        "",
        "    if daemon.dispatch_vfs_mkdirat(&mut rt_r7, disk_img, nr.AT_FDCWD, b\"/data/dgen\", 493u32) != 0isize { return 209i32; }",
        "    let dgen_fd = daemon.dispatch_vfs_openat(&mut rt_r7, disk_img, nr.AT_FDCWD, b\"/data/dgen\", nr.O_RDONLY, 0u32) as% i32;",
        "    if dgen_fd < 0i32 { return 210i32; }",
        "    if daemon.dispatch_vfs_unlinkat(&mut rt_r7, disk_img, nr.AT_FDCWD, b\"/data/dgen\", 0x200u32) != 0isize { return 211i32; }",
        "    if daemon.dispatch_vfs_mkdirat(&mut rt_r7, disk_img, nr.AT_FDCWD, b\"/data/dgen\", 493u32) != 0isize { return 212i32; }",
        "    let mut st_dgen: [u8; 128] = [0u8; 128];",
        "    if daemon.dispatch_vfs_fstat(&rt_r7, dgen_fd, &mut st_dgen) >= 0isize { return 213i32; }",
        "    let _ = daemon.dispatch_close_fd(&mut rt_r7, dgen_fd);",
        "    if !nr.is_kernel_abi_collision(nr.NR_WAIT4) { return 214i32; }",
        "",
        "    if daemon.vma_mmap_backed(&mut rt_r7, 0x900000u64, 4096u64, vma_fork.PROT_NONE, vma_fork.MAP_PRIVATE | vma_fork.MAP_ANONYMOUS, vma_fork.VmaKind.Anonymous, 0u64, 0u64) < 0isize { return 215i32; }",
        "    let Option.Some(ps0) = daemon.elf_get_proc_slot(&rt_r7, 0usize) else { return 216i32; };",
        "    if vmsa.lookup_el0_leaf_pte(&ps0.pt, &rt_r7.phys_pool, 0x900000u64).is_some() { return 217i32; }",
        "    if daemon.vma_mmap_backed(&mut rt_r7, 0x910000u64, 4096u64, vma_fork.PROT_READ | vma_fork.PROT_WRITE, vma_fork.MAP_PRIVATE | vma_fork.MAP_ANONYMOUS, vma_fork.VmaKind.Anonymous, 0u64, 0u64) < 0isize { return 218i32; }",
        "    if rt_r7.proc_vmas[0].madvise(0x910000u64, 4096u64, vma_fork.MADV_DONTFORK) != 0isize { return 219i32; }",
        "    let fork_tid = daemon.dispatch_clone_thread(&mut rt_r7, 0u64, 0xA00000u64, 8192u64, 0u64, 0u64, 0u64);",
        "    if fork_tid <= 0isize { return 220i32; }",
        "    let Option.Some(ps1) = daemon.elf_get_proc_slot(&rt_r7, 1usize) else { return 221i32; };",
        "    if vmsa.lookup_el0_leaf_pte(&ps1.pt, &rt_r7.phys_pool, 0x910000u64).is_some() { return 222i32; }",
        "    let vclone = vma_fork.init_vma_space(1u64, 1u32);",
        "    let mut ptid: i32 = 0i32;",
        "    let cargs = vma_fork.CloneArgs.{ flags: vma_fork.CLONE_THREAD | vma_fork.CLONE_SIGHAND | vma_fork.CLONE_VM | vma_fork.CLONE_SETTLS, pidfd: 0u64, child_tid: 0u64, parent_tid: 0u64, exit_signal: 0u64, stack_base: 0x700000u64, stack_size: 4096u64, tls: elf_loader.EL0_USER_LIMIT, saved_x5: 0u64 };",
        "    if vclone.prepare_clone(cargs, 2i32, &mut ptid).is_ok() { return 223i32; }",
        "    if daemon.dispatch_futex_op(&mut rt_r7, elf_loader.EL0_USER_LIMIT, vma_fork.FUTEX_WAIT, 0u32, 0u32, 0u64) >= 0isize { return 224i32; }",
        "    let mut uc: [u8; 512] = [0u8; 512];",
        "    write_u64_le_buf(&mut uc, signal.UCONTEXT_SP_OFF, 0x1001u64);",
        "    write_u64_le_buf(&mut uc, signal.UCONTEXT_PC_OFF, 0x400000u64);",
        "    let empty_extra: [u8; 1] = [0u8; 1];",
        "    if signal.validate_rt_sigreturn_ucontext(&uc, &empty_extra).is_ok() { return 225i32; }",
        "    write_u64_le_buf(&mut uc, signal.UCONTEXT_SP_OFF, 0x10000u64);",
        "    write_u64_le_buf(&mut uc, signal.UCONTEXT_PC_OFF, 0u64);",
        "    if signal.validate_rt_sigreturn_ucontext(&uc, &empty_extra).is_ok() { return 226i32; }",
        "",
        "    for _mi in 0usize..10usize {",
        "        let m_tmp = daemon.dispatch_memfd_create_with_arena(&mut rt_r7, 0u32, 256usize, true);",
        "        if m_tmp < 0isize { return 227i32; }",
        "        if daemon.dispatch_close_fd(&mut rt_r7, m_tmp as% i32) != 0isize { return 228i32; }",
        "    }",
        "    let mut pair_dom: [i32; 2] = [0i32; 2];",
        "    if daemon.dispatch_socketpair_unix_rt(&mut rt_r7, socket_pty.AF_UNIX, socket_pty.SOCK_STREAM, 0u32, &mut pair_dom) != 0isize { return 229i32; }",
        "    let m_wl = daemon.dispatch_memfd_create_with_arena(&mut rt_r7, 0u32, 256usize, true);",
        "    if m_wl < 0isize { return 230i32; }",
        "    if daemon.dispatch_scm_rights_sendmsg(&mut rt_r7, pair_dom[0], b\"wiremsg1\", m_wl as% i32, socket_pty.RIGHT_READ, 99u32) <= 0isize { return 231i32; }",
        "    let pool_bad: [u32; 256] = [0u32; 256];",
        "    let mut fb_bad: [u32; 256] = [0u32; 256];",
        "    let fb_info_bad = ramfb.SimpleFbInfo.{ phys_base: 0x5000_0000u64, fb_bytes: 1024usize, width: 16u32, height: 16u32, stride: 64u32, fourcc: ring_proto.DRM_FORMAT_XRGB8888 };",
        "    if daemon.dispatch_wl_shm_recvmsg_and_composite(&mut rt_r7, pair_dom[1], &pool_bad, 0x8000_0000u64, fb_info_bad, &mut fb_bad, 0u32, 0u32, brace_shell.Z_APP_SURFACE).is_ok() { return 232i32; }",
        "    let _ = daemon.dispatch_close_fd(&mut rt_r7, m_wl as% i32);",
        "    let _ = daemon.dispatch_close_fd(&mut rt_r7, pair_dom[0]);",
        "    let _ = daemon.dispatch_close_fd(&mut rt_r7, pair_dom[1]);",
        "",
        "    let mut ctx = sys_dispatch.init_context(10i32, 1u32, 1u64);",
        "    let waitid_rc = sys_dispatch.dispatch_syscall(&mut ctx, sys_dispatch.SyscallArgs.{ nr_id: nr.NR_WAITID, a0: 0usize, a1: 0usize, a2: 0usize, a3: 0usize, a4: 0usize, a5: 0usize, saved_x5: 0u64 });",
        "    if waitid_rc != -nr.ECHILD { return 233i32; }",
        "    let ep1 = sys_dispatch.dispatch_syscall(&mut ctx, sys_dispatch.SyscallArgs.{ nr_id: nr.NR_EPOLL_CREATE1, a0: 0usize, a1: 0usize, a2: 0usize, a3: 0usize, a4: 0usize, a5: 0usize, saved_x5: 0u64 }) as% i32;",
        "    let ep2 = sys_dispatch.dispatch_syscall(&mut ctx, sys_dispatch.SyscallArgs.{ nr_id: nr.NR_EPOLL_CREATE1, a0: 0usize, a1: 0usize, a2: 0usize, a3: 0usize, a4: 0usize, a5: 0usize, saved_x5: 0u64 }) as% i32;",
        "    let ep1_dup = sys_dispatch.dispatch_syscall(&mut ctx, sys_dispatch.SyscallArgs.{ nr_id: nr.NR_DUP, a0: ep1 as% usize, a1: 0usize, a2: 0usize, a3: 0usize, a4: 0usize, a5: 0usize, saved_x5: 0u64 }) as% i32;",
        "    if ep1 < 0i32 || ep2 < 0i32 || ep1_dup < 0i32 { return 234i32; }",
        "    if sys_dispatch.dispatch_syscall(&mut ctx, sys_dispatch.SyscallArgs.{ nr_id: nr.NR_EPOLL_CTL, a0: ep1 as% usize, a1: epoll_pipe.EPOLL_CTL_ADD as usize, a2: ep2 as% usize, a3: epoll_pipe.EPOLLIN as usize, a4: 0usize, a5: 0usize, saved_x5: 0u64 }) != 0isize { return 235i32; }",
        "    if sys_dispatch.dispatch_syscall(&mut ctx, sys_dispatch.SyscallArgs.{ nr_id: nr.NR_EPOLL_CTL, a0: ep2 as% usize, a1: epoll_pipe.EPOLL_CTL_ADD as usize, a2: ep1_dup as% usize, a3: epoll_pipe.EPOLLIN as usize, a4: 0usize, a5: 0usize, saved_x5: 0u64 }) != -nr.ELOOP { return 236i32; }",
        "",
        "    let ptmx = sys_dispatch.dispatch_openat_path(&mut ctx, b\"/dev/ptmx\", nr.O_RDWR) as% i32;",
        "    if ptmx < 0i32 { return 237i32; }",
        "    let _ = sys_dispatch.dispatch_pty_ioctl(&mut ctx, ptmx, socket_pty.TIOCSPTLCK, socket_pty.PtyIoctlArg.Lock(0i32));",
        "    let pts0 = sys_dispatch.dispatch_openat_path(&mut ctx, b\"/dev/pts/0\", nr.O_RDWR) as% i32;",
        "    if pts0 < 0i32 { return 238i32; }",
        "    if sys_dispatch.dispatch_write_fd(&mut ctx, pts0, b\"ok\") != 2isize { return 239i32; }",
        "    let mut pty_rbuf: [u8; 8] = [0u8; 8];",
        "    if sys_dispatch.dispatch_read_fd(&mut ctx, ptmx, &mut pty_rbuf) != 2isize { return 240i32; }",
        "    if pty_rbuf[0] != 111u8 || pty_rbuf[1] != 107u8 { return 241i32; }",
        "",
        "    let free_before = rt_r7.phys_pool.free_count;",
        "    let mut rt_eb = daemon.dispatch_runtime_new(64u32, 64u32, false);",
        "    if !daemon.dispatch_bind_phys_ram(&mut rt_eb, phys_ram, 0x4000_0000usize) { return 242i32; }",
        "    let pool_before = rt_eb.phys_pool.free_count;",
        "    if daemon.dispatch_load_elf(&mut rt_eb, 0usize, r7_stack_x, phys_ram, 0x0000_0000_0040_0000u64, 0x500000u64).is_ok() { return 243i32; }",
        "    if daemon.dispatch_load_elf(&mut rt_eb, 0usize, r7_many, phys_ram, 0x0000_0000_0040_0000u64, 0x500000u64).is_ok() { return 244i32; }",
        "    if daemon.dispatch_load_elf(&mut rt_eb, 0usize, r7_relr, phys_ram, 0x0000_0000_0040_0000u64, 0x500000u64).is_ok() { return 245i32; }",
        "    if daemon.dispatch_load_elf(&mut rt_eb, 0usize, r7_tls, phys_ram, 0x0000_0000_0040_0000u64, 0x500000u64).is_ok() { return 246i32; }",
        "    let Option.Some(ps_eb) = daemon.elf_get_proc_slot(&rt_eb, 0usize) else { return 247i32; };",
        "    if ps_eb.pt.mapped_pages != 0u32 || rt_eb.proc_vmas[0].overlaps_range(0x400000u64, 0x10000u64) || rt_eb.phys_pool.free_count + ((ps_eb.pt.pt_pages as usize) - 1usize) != pool_before { return 247i32; }",
        "    if rt_r7.phys_pool.free_count != free_before { return 247i32; }",
        "",
        "    let lfd = daemon.dispatch_socket_create(&mut rt_r7, nr.AF_INET, socket_pty.SOCK_STREAM, nr.IPPROTO_TCP) as% i32;",
        "    let cfd = daemon.dispatch_socket_create(&mut rt_r7, nr.AF_INET, socket_pty.SOCK_STREAM, nr.IPPROTO_TCP) as% i32;",
        "    if lfd < 0i32 || cfd < 0i32 { return 248i32; }",
        "    if daemon.dispatch_socket_bind(&mut rt_r7, lfd, daemon.DEFAULT_LOCAL_IP, 8090u16) != 0isize { return 249i32; }",
        "    if daemon.dispatch_socket_listen(&mut rt_r7, lfd, 4i32) != 0isize { return 250i32; }",
        "    let mut r7_syn: [u8; 256] = [0u8; 256];",
        "    let r7_syn_len = daemon.dispatch_socket_connect(&mut rt_r7, cfd, daemon.DEFAULT_LOCAL_IP, 8090u16, daemon.DEFAULT_LOCAL_MAC, &mut r7_syn);",
        "    if r7_syn_len <= 0isize { return 251i32; }",
        "    let mut r7_sa: [u8; 256] = [0u8; 256];",
        "    let Result.Ok(r7_sa_len) = daemon.dispatch_socket_rx_virtio_pkt(&mut rt_r7, &r7_syn[0usize..(r7_syn_len as% usize)], &mut r7_sa) else { return 251i32; };",
        "    let mut r7_ack: [u8; 256] = [0u8; 256];",
        "    let Result.Ok(r7_ack_len) = daemon.dispatch_socket_rx_virtio_pkt(&mut rt_r7, &r7_sa[0usize..r7_sa_len], &mut r7_ack) else { return 251i32; };",
        "    let mut r7_rep: [u8; 256] = [0u8; 256];",
        "    let Result.Ok(_) = daemon.dispatch_socket_rx_virtio_pkt(&mut rt_r7, &r7_ack[0usize..r7_ack_len], &mut r7_rep) else { return 251i32; };",
        "    let Result.Ok((acc_fd, _, _)) = daemon.dispatch_socket_accept(&mut rt_r7, lfd) else { return 252i32; };",
        "    let _ = daemon.dispatch_close_fd(&mut rt_r7, acc_fd);",
        "    match daemon.dispatch_socket_accept(&mut rt_r7, lfd) {",
        "        Result.Err(e2) => { if e2 != -nr.EAGAIN { return 253i32; } }",
        "        Result.Ok(_) => { return 254i32; }",
        "    }",
        "    return 0i32;",
        "}",
        "",
        "fn main() {",
        "    let Result.Ok(exec_v) = io.read_file(\"exec.elf\") else { io.eprint(\"ERR: read exec.elf\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let Result.Ok(pie_v) = io.read_file(\"pie.elf\") else { io.eprint(\"ERR: read pie.elf\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let Result.Ok(interp_v) = io.read_file(\"interp.elf\") else { io.eprint(\"ERR: read interp.elf\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let Result.Ok(exec_wrap_v) = io.read_file(\"exec_wrap.elf\") else { io.eprint(\"ERR: read exec_wrap.elf\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let Result.Ok(pie_rela_v) = io.read_file(\"pie_rela_text.elf\") else { io.eprint(\"ERR: read pie_rela_text.elf\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let Result.Ok(pie_relro_oob_v) = io.read_file(\"pie_relro_oob.elf\") else { io.eprint(\"ERR: read pie_relro_oob.elf\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let Result.Ok(pie_relro_sub_v) = io.read_file(\"pie_relro_sub.elf\") else { io.eprint(\"ERR: read pie_relro_sub.elf\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let Result.Ok(r7_sx_v) = io.read_file(\"r7_stack_x.elf\") else { io.eprint(\"ERR: read r7_stack_x.elf\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let Result.Ok(r7_many_v) = io.read_file(\"r7_many.elf\") else { io.eprint(\"ERR: read r7_many.elf\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let Result.Ok(r7_relr_v) = io.read_file(\"r7_relr.elf\") else { io.eprint(\"ERR: read r7_relr.elf\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let Result.Ok(r7_tls_v) = io.read_file(\"r7_tls.elf\") else { io.eprint(\"ERR: read r7_tls.elf\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let Result.Ok(mut disk_v) = io.read_file(\"brfs.img\") else { io.eprint(\"ERR: read brfs.img\\n\"); let z: u32 = 0u32; let _ = 1u32 / z; return; };",
        "    let mut phys_ram: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(1056768usize);",
        "    for _i in 0usize..1056768usize {",
        "        phys_ram.push(0u8);",
        "    }",
        "    let rc1 = test_elf_differential(exec_v.as_slice(), pie_v.as_slice(), interp_v.as_slice(), phys_ram.as_mut_slice());",
        "    if rc1 != 0i32 {",
        "        io.eprint(f\"ERR: test_elf_differential failed rc1={rc1}\\n\");",
        "        let z1: u32 = 0u32;",
        "        let _ = 1u32 / z1;",
        "    }",
        "    let rc2 = test_vfs_threads_net_wayland(disk_v.as_mut_slice(), phys_ram.as_mut_slice());",
        "    if rc2 != 0i32 {",
        "        io.eprint(f\"ERR: test_vfs_threads_net_wayland failed rc2={rc2}\\n\");",
        "        let z2: u32 = 0u32;",
        "        let _ = 1u32 / z2;",
        "    }",
        "    let rc3 = test_redteam_wave2(exec_wrap_v.as_slice(), pie_rela_v.as_slice(), pie_relro_oob_v.as_slice(), pie_relro_sub_v.as_slice(), disk_v.as_mut_slice(), phys_ram.as_mut_slice());",
        "    if rc3 != 0i32 {",
        "        io.eprint(f\"ERR: test_redteam_wave2 failed rc3={rc3}\\n\");",
        "        let z3: u32 = 0u32;",
        "        let _ = 1u32 / z3;",
        "    }",
        "    let rc4 = test_redteam_r7(r7_sx_v.as_slice(), r7_many_v.as_slice(), r7_relr_v.as_slice(), r7_tls_v.as_slice(), disk_v.as_mut_slice(), phys_ram.as_mut_slice());",
        "    if rc4 != 0i32 {",
        "        io.eprint(f\"ERR: test_redteam_r7 failed rc4={rc4}\\n\");",
        "        let z4: u32 = 0u32;",
        "        let _ = 1u32 / z4;",
        "    }",
        "    io.print(\"LINUXD_ORACLE_OK\\n\");",
        "}",
        "",
    ]
    return "\n".join(lines)


MUTANTS = [
    (
        "M1_jitless_wx_mmap_bypass",
        "linuxd/src/vma_fork.stv",
        "return (prot & (~PROT_ALL)) == 0u32 && !((prot & PROT_WRITE) != 0u32 && (prot & PROT_EXEC) != 0u32);",
        "return (prot & (~PROT_ALL)) == 0u32;",
    ),
    (
        "M2_elf_wx_segment_bypass",
        "linuxd/src/elf_loader.stv",
        "if (ph.p_flags & PF_W) != 0u32 && (ph.p_flags & PF_X) != 0u32 {",
        "if false && (ph.p_flags & PF_W) != 0u32 && (ph.p_flags & PF_X) != 0u32 {",
    ),
    (
        "M3_scm_rights_grant_bypass",
        "linuxd/src/socket_pty.stv",
        "if (parent_r & RIGHT_GRANT) == 0u32 {",
        "if false && (parent_r & RIGHT_GRANT) == 0u32 {",
    ),
    (
        "M4_usr_ro_dircap_escalation",
        "linuxd/src/daemon.stv",
        "let Result.Ok(ro_root) = cap_vfs.vfs_root_cap(&rt.brfs_vol, cap_vfs.RIGHTS_RO_BUNDLE, 8usize) else {",
        "let Result.Ok(ro_root) = cap_vfs.vfs_root_cap(&rt.brfs_vol, cap_vfs.RIGHTS_RW_DATA, 8usize) else {",
    ),
    (
        "M5_relro_freeze_disabled",
        "linuxd/src/daemon.stv",
        "remap_page_prot_rt(rt, proc_idx, cur_r, vma_fork.PROT_READ)?;",
        "remap_page_prot_rt(rt, proc_idx, cur_r, vma_fork.PROT_READ | vma_fork.PROT_WRITE)?;",
    ),
    (
        "M6_rela_relative_bias_zeroed",
        "linuxd/src/dyn_reloc.stv",
        "value: load_bias +% addend_u,",
        "value: addend_u,",
    ),
]


def _add_tar_bytes(tf, arcname, raw_bytes):
    ti = tarfile.TarInfo(name=arcname)
    ti.size = len(raw_bytes)
    ti.mode = 0o644
    tf.addfile(ti, io.BytesIO(raw_bytes))


def compile_real_aarch64_elfs_in_vm(lima_vm):
    c_buf = io.BytesIO()
    with tarfile.open(fileobj=c_buf, mode="w") as tf:
        _add_tar_bytes(tf, "exec.c", render_test_c_exec().encode("utf-8"))
        _add_tar_bytes(tf, "pie.c", render_test_c_pie().encode("utf-8"))
        _add_tar_bytes(tf, "interp.c", render_test_c_interp().encode("utf-8"))

    script = (
        "set -e\n"
        "TMP=$(mktemp -d /tmp/linuxd-cc-XXXXXX)\n"
        "trap 'rm -rf \"$TMP\"' EXIT\n"
        "tar -xf - -C \"$TMP\"\n"
        "aarch64-linux-gnu-gcc -nostdlib -static -Wl,-z,separate-code -Wl,-z,max-page-size=4096 -Wl,--build-id=none \"$TMP/exec.c\" -o \"$TMP/exec.elf\"\n"
        "aarch64-linux-gnu-gcc -nostdlib -fPIE -pie -Wl,-z,separate-code -Wl,-z,max-page-size=4096 -Wl,--build-id=none \"$TMP/pie.c\" -o \"$TMP/pie.elf\"\n"
        "aarch64-linux-gnu-gcc -nostdlib -fPIE -pie -Wl,-z,max-page-size=4096 -Wl,--build-id=none \"$TMP/interp.c\" -o \"$TMP/interp.elf\"\n"
        "python3 -c 'import json,base64,sys; d=sys.argv[1]; print(json.dumps({n: base64.b64encode(open(f\"{d}/{n}\", \"rb\").read()).decode() for n in (\"exec.elf\",\"pie.elf\",\"interp.elf\")}))' \"$TMP\"\n"
    )
    if platform.system() == "Linux":
        res = subprocess.run(["sh", "-c", script], input=c_buf.getvalue(), capture_output=True)
    else:
        res = subprocess.run(["limactl", "shell", lima_vm, "--", "sh", "-c", script], input=c_buf.getvalue(), capture_output=True)
    assert res.returncode == 0, f"failed compiling real aarch64-linux ELFs:\n{res.stderr.decode()}"
    payload = json.loads(res.stdout.decode("utf-8"))
    return (
        base64.b64decode(payload["exec.elf"]),
        base64.b64decode(payload["pie.elf"]),
        base64.b64decode(payload["interp.elf"]),
    )


def run_linuxd_suite(lima_vm):
    archive_path, target = locate_archive(platform.system(), lima_vm)
    exec_bytes, pie_bytes, interp_bytes = compile_real_aarch64_elfs_in_vm(lima_vm)
    exec_gt = parse_elf64_ground_truth(exec_bytes, 0)
    pie_gt = parse_elf64_ground_truth(pie_bytes, 0x0000_0000_0040_0000)
    interp_gt = parse_elf64_ground_truth(interp_bytes, 0x0000_7FFF_F400_0000)

    with tempfile.TemporaryDirectory(prefix="brace-brfs-") as td:
        td_path = Path(td)
        tree_dir = td_path / "rootfs"
        (tree_dir / "usr" / "bin").mkdir(parents=True)
        (tree_dir / "usr" / "lib").mkdir(parents=True)
        (tree_dir / "data").mkdir(parents=True)
        (tree_dir / "usr" / "bin" / "app.elf").write_bytes(exec_bytes)
        (tree_dir / "usr" / "lib" / "libdemo.so").write_bytes(pie_bytes[:256])
        (tree_dir / "data" / "config.txt").write_bytes(b"mode=jitless\n")
        (tree_dir / "data" / "hello.txt").write_bytes(b"brace-os\n")
        brfs_img_path = td_path / "brfs.img"
        mkfs_brfs.build_image(tree_dir, brfs_img_path, total_blocks=64, ro_prefixes=("/usr", "/lib"))
        brfs_bytes = brfs_img_path.read_bytes()
        brfs_sectors = len(brfs_bytes) // 512

    payload_buf = io.BytesIO()
    mutant_meta = []
    with tarfile.open(fileobj=payload_buf, mode="w") as tf:
        _add_tar_bytes(tf, "oracle/stave.toml", render_oracle_toml().encode("utf-8"))
        _add_tar_bytes(
            tf,
            "oracle/src/main.stv",
            render_oracle_stv(exec_gt, pie_gt, interp_gt, brfs_sectors).encode("utf-8"),
        )
        _add_tar_bytes(tf, "exec.elf", exec_bytes)
        _add_tar_bytes(tf, "pie.elf", pie_bytes)
        _add_tar_bytes(tf, "interp.elf", interp_bytes)
        _add_tar_bytes(tf, "exec_wrap.elf", build_crafted_exec_wrap_elf())
        _add_tar_bytes(tf, "pie_rela_text.elf", build_crafted_pie_elf(rela_into_text=True))
        _add_tar_bytes(tf, "pie_relro_oob.elf", build_crafted_pie_elf(relro_vaddr=0x90000000, relro_memsz=0x2000))
        _add_tar_bytes(tf, "pie_relro_sub.elf", build_crafted_pie_elf(relro_vaddr=0x2100, relro_memsz=0x100))
        _add_tar_bytes(tf, "r7_stack_x.elf", build_crafted_r7_elf("gnu_stack_x"))
        _add_tar_bytes(tf, "r7_many.elf", build_crafted_r7_elf("many_loads"))
        _add_tar_bytes(tf, "r7_relr.elf", build_crafted_r7_elf("dt_relr"))
        _add_tar_bytes(tf, "r7_tls.elf", build_crafted_r7_elf("tls_no_pt_tls"))
        _add_tar_bytes(tf, "brfs.img", brfs_bytes)
        _add_tar_bytes(tf, "intrinsics_userland.stv", render_userland_intrinsics_stv().encode("utf-8"))
        for idx, (mname, rel_file, orig, mut) in enumerate(MUTANTS):
            orig_text = (ROOT / rel_file).read_text(encoding="utf-8")
            assert orig in orig_text, f"missing mutant anchor in {rel_file}: {mname}"
            m_src = orig_text.replace(orig, mut, 1)
            _add_tar_bytes(tf, f"mutants/mut_{idx}.stv", m_src.encode("utf-8"))
            mutant_meta.append((mname, rel_file, f"mutants/mut_{idx}.stv"))

    q_arch = shlex.quote(archive_path)
    q_root = shlex.quote(str(ROOT))
    q_target = shlex.quote(target)

    mut_cases = []
    for idx, (mname, rel_file, mrel) in enumerate(mutant_meta):
        mut_cases.append(
            f'cp "$TMP/in/{mrel}" "$TMP/ws/{rel_file}"\n'
            f'if "$STAVE" build oracle --target {q_target} -o "$TMP/ws/oracle_mut_{idx}" >/dev/null 2>&1; then\n'
            f'  if "$TMP/ws/oracle_mut_{idx}" >/dev/null 2>&1; then\n'
            f'    echo "MUTANT_SURVIVED:{mname}"\n'
            f'    exit 99\n'
            f'  fi\n'
            f'fi\n'
            f'echo "MUTANT_KILLED:{mname}"\n'
            f'cp {q_root}/{rel_file} "$TMP/ws/{rel_file}"\n'
        )

    script = (
        "set -e\n"
        "TMP=$(mktemp -d /tmp/linuxd-vm-XXXXXX)\n"
        "trap 'rm -rf \"$TMP\"' EXIT\n"
        "mkdir -p \"$TMP/stave\" \"$TMP/in\" \"$TMP/ws\"\n"
        "tar -xf - -C \"$TMP/in\"\n"
        f"tar -xJf {q_arch} -C \"$TMP/stave\"\n"
        "STAVE=$(find \"$TMP/stave\" -type f -name stave -path '*/bin/*' | head -n 1)\n"
        f"for d in kernel drivers linuxd mobile ui fs net shell; do cp -a {q_root}/\"$d\" \"$TMP/ws/$d\"; done\n"
        "cp -a \"$TMP/in/oracle\" \"$TMP/ws/oracle\"\n"
        "cp \"$TMP/in/exec.elf\" \"$TMP/ws/exec.elf\"\n"
        "cp \"$TMP/in/pie.elf\" \"$TMP/ws/pie.elf\"\n"
        "cp \"$TMP/in/interp.elf\" \"$TMP/ws/interp.elf\"\n"
        "cp \"$TMP/in/exec_wrap.elf\" \"$TMP/ws/exec_wrap.elf\"\n"
        "cp \"$TMP/in/pie_rela_text.elf\" \"$TMP/ws/pie_rela_text.elf\"\n"
        "cp \"$TMP/in/pie_relro_oob.elf\" \"$TMP/ws/pie_relro_oob.elf\"\n"
        "cp \"$TMP/in/pie_relro_sub.elf\" \"$TMP/ws/pie_relro_sub.elf\"\n"
        "cp \"$TMP/in/r7_stack_x.elf\" \"$TMP/ws/r7_stack_x.elf\"\n"
        "cp \"$TMP/in/r7_many.elf\" \"$TMP/ws/r7_many.elf\"\n"
        "cp \"$TMP/in/r7_relr.elf\" \"$TMP/ws/r7_relr.elf\"\n"
        "cp \"$TMP/in/r7_tls.elf\" \"$TMP/ws/r7_tls.elf\"\n"
        "cp \"$TMP/in/brfs.img\" \"$TMP/ws/brfs.img\"\n"
        "cp \"$TMP/in/intrinsics_userland.stv\" \"$TMP/ws/kernel/hal/src/intrinsics.stv\"\n"
        "cp \"$TMP/ws/linuxd/src/dispatch.stv\" \"$TMP/ws/linuxd/src/sys_dispatch.stv\"\n"
        "cd \"$TMP/ws\"\n"
        "python3 -c 'import pathlib; p=pathlib.Path(\"kernel/core/src/entry.stv\"); p.write_text(p.read_text().replace(\"allocator kernel_core.slab;\\n\", \"\")); s=pathlib.Path(\"kernel/core/src/slab.stv\"); s.write_text(s.read_text().replace(\"    if va_base != pool.base_pa + KERNEL_VA_OFFSET {\\n        return false;\\n    }\\n\", \"\"))'\n"
        f"\"$STAVE\" build oracle --target {q_target} -o \"$TMP/ws/oracle_bin\"\n"
        "\"$TMP/ws/oracle_bin\"\n"
        + "\n".join(mut_cases)
    )

    if platform.system() == "Linux":
        res = subprocess.run(["sh", "-c", script], input=payload_buf.getvalue(), capture_output=True)
    else:
        res = subprocess.run(["limactl", "shell", lima_vm, "--", "sh", "-c", script], input=payload_buf.getvalue(), capture_output=True)

    out = (res.stdout.decode("utf-8", errors="replace") + "\n" + res.stderr.decode("utf-8", errors="replace")).strip()
    assert res.returncode == 0, f"linuxd oracle/mutant run failed (rc={res.returncode}):\n{out}"
    assert "LINUXD_ORACLE_OK" in out, f"missing LINUXD_ORACLE_OK in output:\n{out}"
    killed = [line for line in out.splitlines() if line.startswith("MUTANT_KILLED:")]
    assert len(killed) == len(MUTANTS), f"expected {len(MUTANTS)} killed mutants, got {len(killed)}:\n{out}"
    return len(killed), len(MUTANTS)


def main():
    parser = argparse.ArgumentParser(add_help=True)
    parser.add_argument("--lima-vm", default=os.environ.get("BRACE_LIMA_VM", "default"))
    args = parser.parse_args()

    check_hygiene_and_lint()
    killed, total = run_linuxd_suite(args.lima_vm)
    print(f"verify_linuxd_e2e_mutants: differential=PASS e2e=PASS redteam=PASS mutants_killed={killed}/{total} PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
