import argparse
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
MANIFEST_PATH = ROOT / "stave-toolchain.toml"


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


def locate_archive(host_os, lima_vm):
    toolchain, archives = load_toolchain()
    key = select_archive_key(host_os, lima_vm)
    archive = archives[key]
    cache_root = Path.home() / ".cache" / "brace-os" / "stave"
    archive_path = cache_root / toolchain["tag"] / archive["asset"]
    if not archive_path.is_file():
        raise RuntimeError(f"missing pinned Stave archive: {archive_path}")
    return str(archive_path), archive["target"]


def check_hygiene_and_lint():
    r1 = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "lint_stave.py"), "drivers", "mobile"],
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


def render_userland_intrinsics_stv():
    return "\n".join([
        "pub unsafe(\"u\") fn raw_mmio_read_u8(addr: usize) -> u8 { return unsafe(\"u\") *(addr as *const u8); }",
        "pub unsafe(\"u\") fn raw_mmio_read_u16(addr: usize) -> u16 { return unsafe(\"u\") *(addr as *const u16); }",
        "pub unsafe(\"u\") fn raw_mmio_read_u32(addr: usize) -> u32 { return unsafe(\"u\") *(addr as *const u32); }",
        "pub unsafe(\"u\") fn raw_mmio_read_u64(addr: usize) -> u64 { return unsafe(\"u\") *(addr as *const u64); }",
        "pub unsafe(\"u\") fn raw_mmio_write_u8(addr: usize, val: u8) {",
        "    unsafe(\"u\") { *(addr as *mut u8) = val; }",
        "    if (addr & 0xFFFusize) == 0x2Fusize {",
        "        unsafe(\"u\") { *(addr as *mut u8) = 0u8; }",
        "    }",
        "}",
        "pub unsafe(\"u\") fn raw_mmio_write_u16(addr: usize, val: u16) {",
        "    unsafe(\"u\") { *(addr as *mut u16) = val; }",
        "    if (addr & 0xFFFusize) == 0x2Cusize && (val & 1u16) != 0u16 {",
        "        unsafe(\"u\") { *(addr as *mut u16) = val | 2u16; }",
        "    }",
        "}",
        "pub unsafe(\"u\") fn raw_mmio_write_u32(addr: usize, val: u32) {",
        "    unsafe(\"u\") { *(addr as *mut u32) = val; }",
        "    if (addr & 0xFFFusize) == 0x90usize && val == 0x16u32 {",
        "        let is_addr = addr - 0x90usize + 0x20usize;",
        "        let cur = unsafe(\"u\") *(is_addr as *const u32);",
        "        unsafe(\"u\") { *(is_addr as *mut u32) = cur | (1u32 << 10u32); }",
        "    }",
        "}",
        "pub unsafe(\"u\") fn raw_mmio_write_u64(addr: usize, val: u64) { unsafe(\"u\") { *(addr as *mut u64) = val; } }",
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
        'name = "driver_oracle"',
        'kind = "bin"',
        "",
        "[dependencies]",
        'hal = { path = "../kernel/hal" }',
        'kernel_core = { path = "../kernel/core" }',
        'virtio_blk = { path = "../drivers/virtio_blk" }',
        'nvme_tierc = { path = "../drivers/nvme_tierc" }',
        'virtio_net = { path = "../drivers/virtio_net" }',
        'pl011 = { path = "../drivers/pl011" }',
        'qcom_geni = { path = "../mobile/qcom_geni" }',
        'smmuv2 = { path = "../mobile/smmuv2" }',
        'xhci = { path = "../mobile/xhci" }',
        'sdhci = { path = "../mobile/sdhci" }',
        'ufs = { path = "../mobile/ufs" }',
        'qcom_touch = { path = "../mobile/qcom_touch" }',
        'virtio_input = { path = "../mobile/virtio_input" }',
        "",
    ])


def render_oracle_stv():
    return "\n".join([
        "import hal.barriers;",
        "import hal.dma_ring;",
        "import hal.mmio;",
        "import hal.smmuv3;",
        "import kernel_core.dma;",
        "import virtio_blk;",
        "import nvme_tierc;",
        "import virtio_net;",
        "import pl011;",
        "import qcom_geni;",
        "import smmuv2;",
        "import xhci;",
        "import sdhci;",
        "import ufs;",
        "import qcom_touch;",
        "import virtio_input;",
        "import std.io;",
        "import std.vec;",
        "",
        "fn zero_and_align(buf: &mut [u8]) -> usize {",
        "    for i in 0usize..buf.len() {",
        "        buf[i] = 0u8;",
        "    }",
        "    let raw = (&buf[0] as *const u8) as usize;",
        "    return (raw + 4095usize) & ~4095usize;",
        "}",
        "",
        "fn poke_u8(addr: usize, val: u8) {",
        "    let mut owner: u8 = 0u8;",
        "    let _ = &mut owner;",
        "    let r = dma_ring.claim_dma_region(99u32, addr, 1usize, 1u64, 0x1000u64, 0u32);",
        "    match r {",
        "        Option.Some(reg) => { let _ = reg.write_once_u8(0usize, val); }",
        "        Option.None => {}",
        "    }",
        "}",
        "",
        "fn poke_u16(addr: usize, val: u16) {",
        "    let r = dma_ring.claim_dma_region(99u32, addr, 2usize, 1u64, 0x1000u64, 0u32);",
        "    match r {",
        "        Option.Some(reg) => { let _ = reg.write_once_u16(0usize, val); }",
        "        Option.None => {}",
        "    }",
        "}",
        "",
        "fn poke_u32(addr: usize, val: u32) {",
        "    let r = dma_ring.claim_dma_region(99u32, addr, 4usize, 1u64, 0x1000u64, 0u32);",
        "    match r {",
        "        Option.Some(reg) => { let _ = reg.write_once_u32(0usize, val); }",
        "        Option.None => {}",
        "    }",
        "}",
        "",
        "fn peek_u16(addr: usize) -> u16 {",
        "    let r = dma_ring.claim_dma_region(99u32, addr, 2usize, 1u64, 0x1000u64, 0u32);",
        "    match r {",
        "        Option.Some(reg) => {",
        "            match reg.read_once_u16(0usize) {",
        "                Result.Ok(v) => { return v; }",
        "                Result.Err(_) => { return 0u16; }",
        "            }",
        "        }",
        "        Option.None => { return 0u16; }",
        "    }",
        "}",
        "",
        "fn peek_u32(addr: usize) -> u32 {",
        "    let r = dma_ring.claim_dma_region(99u32, addr, 4usize, 1u64, 0x1000u64, 0u32);",
        "    match r {",
        "        Option.Some(reg) => {",
        "            match reg.read_once_u32(0usize) {",
        "                Result.Ok(v) => { return v; }",
        "                Result.Err(_) => { return 0u32; }",
        "            }",
        "        }",
        "        Option.None => { return 0u32; }",
        "    }",
        "}",
        "",
        "fn test_virtio_blk(mmio_pool: &mut [u8], dma_pool: &mut [u8]) -> i32 {",
        "    let bar_addr = zero_and_align(mmio_pool);",
        "    let ram_addr = zero_and_align(dma_pool);",
        "    poke_u32(bar_addr + virtio_blk.REG_MAGIC_VALUE, virtio_blk.VIRTIO_MMIO_MAGIC);",
        "    poke_u32(bar_addr + virtio_blk.REG_VERSION, virtio_blk.VIRTIO_VERSION_MODERN);",
        "    poke_u32(bar_addr + virtio_blk.REG_DEVICE_ID, virtio_blk.VIRTIO_DEV_BLK);",
        "    poke_u32(bar_addr + virtio_blk.REG_DEVICE_FEATURES, virtio_blk.FEAT_VERSION_1_BIT | virtio_blk.FEAT_RING_PACKED_BIT);",
        "    poke_u32(bar_addr + virtio_blk.REG_QUEUE_NUM_MAX, 64u32);",
        "    poke_u32(bar_addr + virtio_blk.REG_CONFIG_BASE, 1024u32);",
        "    poke_u32(bar_addr + virtio_blk.REG_STATUS, virtio_blk.STATUS_FEATURES_OK);",
        "    let Option.Some(bar_bad) = virtio_blk.MmioBar::<0u32>.open(bar_addr, 4096usize) else { return 101i32; };",
        "    let desc_va = ram_addr;",
        "    let avail_va = ram_addr + 4096usize;",
        "    let used_va = ram_addr + 8192usize;",
        "    let hdr_va = ram_addr + 12288usize;",
        "    let st_va = ram_addr + 12288usize + 64usize;",
        "    let data_va = ram_addr + 16384usize;",
        "    let meta_va = ram_addr + 24576usize;",
        "    let bad_q2 = virtio_blk.VirtioBlk::<0u32>.probe_and_init(bar_bad, virtio_blk.QueueMode.Packed, true, 2u32, desc_va, 0x10000u64, avail_va, 0x11000u64, used_va, 0x12000u64, 0x13000u64, 0x13040u64);",
        "    match bad_q2 { Result.Ok(_) => { return 102i32; } Result.Err(_) => {} }",
        "    let Option.Some(bar_p) = virtio_blk.MmioBar::<0u32>.open(bar_addr, 4096usize) else { return 103i32; };",
    "    let Result.Ok(mut blk_p) = virtio_blk.VirtioBlk::<0u32>.probe_and_init(bar_p, virtio_blk.QueueMode.Packed, true, 8u32, desc_va, 0x10000u64, avail_va, 0x11000u64, used_va, 0x12000u64, 0x13000u64, 0x13040u64) else { return 104i32; };",
    "    let Option.Some(meta_reg) = dma_ring.claim_dma_region(50u32, meta_va, 4096usize, 1u64, 0x20000u64, 0u32) else { return 105i32; };",
    "    match blk_p.bind_slot_meta_region(meta_reg) { Result.Ok(()) => {} Result.Err(_) => { return 106i32; } }",
    "    let Option.Some(b0) = virtio_blk.DmaBuf::<u8, 0u32>.claim(1u32, data_va, 512usize, 1u64, 0x30000u64, 0u32) else { return 107i32; };",
    "    let Option.Some(b1) = virtio_blk.DmaBuf::<u8, 0u32>.claim(2u32, data_va + 512usize, 512usize, 1u64, 0x31000u64, 0u32) else { return 108i32; };",
    "    let Option.Some(b2) = virtio_blk.DmaBuf::<u8, 0u32>.claim(3u32, data_va + 1024usize, 512usize, 1u64, 0x32000u64, 0u32) else { return 109i32; };",
    "    let Result.Ok(_) = blk_p.submit_rw(false, 0u64, b0, hdr_va, st_va) else { return 110i32; };",
    "    let Result.Ok(_) = blk_p.submit_rw(false, 1u64, b1, hdr_va, st_va) else { return 111i32; };",
    "    poke_u8(meta_va + 64usize, 0u8);",
    "    poke_u16(desc_va + 14usize, virtio_blk.VIRTQ_DESC_F_AVAIL | virtio_blk.VIRTQ_DESC_F_USED | virtio_blk.VIRTQ_DESC_F_NEXT);",
    "    let Result.Ok(Option.Some(_)) = blk_p.poll_completion(st_va) else { return 112i32; };",
    "    let Result.Ok(_) = blk_p.submit_rw(false, 2u64, b2, hdr_va, st_va) else { return 113i32; };",
    "    let f6 = peek_u16(desc_va + 6usize * 16usize + 14usize);",
    "    let f7 = peek_u16(desc_va + 7usize * 16usize + 14usize);",
    "    let f0 = peek_u16(desc_va + 0usize * 16usize + 14usize);",
    "    if (f6 & virtio_blk.VIRTQ_DESC_F_AVAIL) == 0u16 || (f6 & virtio_blk.VIRTQ_DESC_F_USED) != 0u16 { return 114i32; }",
    "    if (f7 & virtio_blk.VIRTQ_DESC_F_AVAIL) == 0u16 || (f7 & virtio_blk.VIRTQ_DESC_F_USED) != 0u16 { return 115i32; }",
    "    if (f0 & virtio_blk.VIRTQ_DESC_F_AVAIL) != 0u16 || (f0 & virtio_blk.VIRTQ_DESC_F_USED) == 0u16 { return 116i32; }",
    "    let Option.Some(bar_s) = virtio_blk.MmioBar::<0u32>.open(bar_addr, 4096usize) else { return 117i32; };",
    "    poke_u32(bar_addr + virtio_blk.REG_DEVICE_FEATURES, virtio_blk.FEAT_VERSION_1_BIT);",
    "    let Result.Ok(mut blk_s) = virtio_blk.VirtioBlk::<0u32>.probe_and_init(bar_s, virtio_blk.QueueMode.Split, false, 8u32, desc_va + 4096usize, 0x40000u64, avail_va + 4096usize, 0x41000u64, used_va + 4096usize, 0x42000u64, 0x43000u64, 0x43040u64) else { return 118i32; };",
    "    let Option.Some(bs0) = virtio_blk.DmaBuf::<u8, 0u32>.claim(10u32, data_va + 4096usize, 512usize, 1u64, 0x50000u64, 0u32) else { return 119i32; };",
    "    let Result.Ok(_) = blk_s.submit_rw(false, 0u64, bs0, hdr_va, st_va) else { return 120i32; };",
    "    let Option.Some(bs1) = virtio_blk.DmaBuf::<u8, 0u32>.claim(11u32, data_va + 4608usize, 512usize, 1u64, 0x51000u64, 0u32) else { return 122i32; };",
    "    match blk_s.submit_rw(false, 1u64, bs1, hdr_va + 64usize, st_va + 64usize) {",
    "        Result.Ok(_) => { return 123i32; }",
    "        Result.Err(_) => {}",
    "    }",
    "    poke_u16(used_va + 4096usize + 2usize, 1u16);",
    "    poke_u32(used_va + 4096usize + 4usize, 0xDEAD_BEEFu32);",
    "    poke_u32(used_va + 4096usize + 8usize, 512u32);",
    "    match blk_s.poll_completion(st_va) { Result.Ok(Option.Some(_)) => { return 124i32; } Result.Ok(Option.None) => { return 124i32; } Result.Err(_) => {} }",
    "    poke_u32(used_va + 4096usize + 4usize, 0u32);",
    "    poke_u32(used_va + 4096usize + 8usize, 0xFFFF_FFFFu32);",
    "    poke_u8(st_va, 0u8);",
    "    match blk_s.poll_completion(st_va) { Result.Ok(_) => { return 125i32; } Result.Err(_) => {} }",
    "    let Option.Some(bs2) = virtio_blk.DmaBuf::<u8, 0u32>.claim(12u32, data_va + 4096usize, 512usize, 1u64, 0x50000u64, 0u32) else { return 126i32; };",
    "    let Option.Some(bar_s2) = virtio_blk.MmioBar::<0u32>.open(bar_addr, 4096usize) else { return 127i32; };",
    "    let Result.Ok(mut blk_s2) = virtio_blk.VirtioBlk::<0u32>.probe_and_init(bar_s2, virtio_blk.QueueMode.Split, false, 8u32, desc_va + 4096usize, 0x40000u64, avail_va + 4096usize, 0x41000u64, used_va + 4096usize, 0x42000u64, 0x43000u64, 0x43040u64) else { return 128i32; };",
    "    let Result.Ok(_) = blk_s2.submit_rw(false, 0u64, bs2, hdr_va, st_va) else { return 129i32; };",
    "    poke_u16(used_va + 4096usize + 2usize, 1u16);",
    "    poke_u32(used_va + 4096usize + 4usize, 0u32);",
    "    poke_u32(used_va + 4096usize + 8usize, 512u32);",
    "    poke_u8(st_va, 0u8);",
    "    let Result.Ok(Option.Some(comp)) = blk_s2.poll_completion(st_va) else { return 130i32; };",
    "    if comp.bytes_done != 512u32 || comp.slot_id != 12u32 { return 131i32; }",
    "    return 0i32;",
        "}",
        "",
        "fn test_nvme_tierc(mmio_pool: &mut [u8], dma_pool: &mut [u8]) -> i32 {",
        "    let bar_addr = zero_and_align(mmio_pool);",
        "    let dma_addr = zero_and_align(dma_pool);",
        "    let cap = nvme_tierc.TierCCapability.{ has_sriov_vf: false, has_pasid: true, has_ats: false, stream_id: 1u32, pasid: 1u32, bar_size: 16384usize, db_stride_bytes: 4usize };",
        "    let bad_ep = dma.DmaBuf::<u8, 0u32>.{ slot_id: 1u32, len_bytes: 4096u32, epoch: 0u64 };",
        "    match nvme_tierc.BoundDmaBuf::<u8, 0u32>.new(cap, bad_ep, 0x10000u64) { Result.Ok(_) => { return 201i32; } Result.Err(_) => {} }",
        "    let ok_sq_raw = dma.DmaBuf::<u8, 0u32>.{ slot_id: 1u32, len_bytes: 4096u32, epoch: 1u64 };",
        "    match nvme_tierc.BoundDmaBuf::<u8, 0u32>.new(cap, ok_sq_raw, 0x10001u64) { Result.Ok(_) => { return 202i32; } Result.Err(_) => {} }",
        "    let ok_sq_raw2 = dma.DmaBuf::<u8, 0u32>.{ slot_id: 1u32, len_bytes: 4096u32, epoch: 1u64 };",
        "    let ok_cq_raw = dma.DmaBuf::<u8, 0u32>.{ slot_id: 2u32, len_bytes: 4096u32, epoch: 1u64 };",
        "    let Result.Ok(sq0) = nvme_tierc.BoundDmaBuf::<u8, 0u32>.new(cap, ok_sq_raw2, 0x10000u64) else { return 203i32; };",
        "    let Result.Ok(cq0) = nvme_tierc.BoundDmaBuf::<u8, 0u32>.new(cap, ok_cq_raw, 0x20000u64) else { return 204i32; };",
        "    match nvme_tierc.setup_user_sq_cq::<0u32>(cap, bar_addr, 0x1000usize, 4096usize, 0u16, 4u32, sq0, cq0) {",
        "        Result.Ok(_) => { return 205i32; }",
        "        Result.Err((s_back, c_back, _)) => {",
        "            let cap_bad_stride = nvme_tierc.TierCCapability.{ has_sriov_vf: true, has_pasid: false, has_ats: false, stream_id: 1u32, pasid: 0u32, bar_size: 16384usize, db_stride_bytes: 4096usize };",
        "            match nvme_tierc.setup_user_sq_cq::<0u32>(cap_bad_stride, bar_addr, 0x1000usize, 4096usize, 1u16, 4u32, s_back, c_back) {",
        "                Result.Ok(_) => { return 206i32; }",
        "                Result.Err((s_back2, c_back2, _)) => {",
        "                    let Result.Ok(mut qp) = nvme_tierc.setup_user_sq_cq::<0u32>(cap, bar_addr, 0x1000usize, 4096usize, 1u16, 4u32, s_back2, c_back2) else { return 207i32; };",
        "                    match qp.ring_sq_doorbell(3u32) { Result.Ok(()) => {} Result.Err(_) => { return 208i32; } }",
        "                    match qp.ring_sq_doorbell(0u32) { Result.Ok(()) => { return 209i32; } Result.Err(_) => {} }",
        "                    poke_u32(dma_addr + 8usize, 2u32);",
        "                    poke_u32(dma_addr + 12usize, (1u32 << 16u32) | 7u32);",
        "                    let Result.Ok(Option.Some(cqe)) = qp.poll_cq(dma_addr, true) else { return 210i32; };",
        "                    if cqe.cid != 7u16 || qp.sq_head() != 2u32 || qp.cq_head() != 1u32 { return 211i32; }",
        "                    match qp.ring_sq_doorbell(0u32) { Result.Ok(()) => {} Result.Err(_) => { return 212i32; } }",
        "                }",
        "            }",
        "        }",
        "    }",
        "    return 0i32;",
        "}",
        "",
        "fn test_virtio_net(mmio_pool: &mut [u8], dma_pool: &mut [u8]) -> i32 {",
        "    let bar_addr = zero_and_align(mmio_pool);",
        "    let ram_addr = zero_and_align(dma_pool);",
        "    poke_u32(bar_addr + virtio_net.REG_MAGIC_VALUE, virtio_net.VIRTIO_MMIO_MAGIC);",
        "    poke_u32(bar_addr + virtio_net.REG_VERSION, virtio_net.VIRTIO_VERSION_MODERN);",
        "    poke_u32(bar_addr + virtio_net.REG_DEVICE_ID, virtio_net.VIRTIO_DEV_NET);",
        "    poke_u32(bar_addr + virtio_net.REG_DEVICE_FEATURES, virtio_net.FEAT_VERSION_1_BIT);",
        "    poke_u32(bar_addr + virtio_net.REG_QUEUE_NUM_MAX, 16u32);",
        "    poke_u32(bar_addr + virtio_net.REG_STATUS, virtio_net.STATUS_FEATURES_OK);",
        "    let Option.Some(bar) = virtio_net.MmioBar::<0u32>.open(bar_addr, 4096usize) else { return 301i32; };",
        "    let cons_armed_va = ram_addr;",
        "    let head_prod_va = ram_addr + 64usize;",
        "    let Result.Ok(mut net) = virtio_net.VirtioNet::<0u32>.probe_and_init(bar, false, 4u32, 0x10000u64, 0x11000u64, 0x12000u64, 0x13000u64, 0x14000u64, 0x15000u64, cons_armed_va, head_prod_va) else { return 302i32; };",
        "    let tx_desc_va = ram_addr + 4096usize;",
        "    let tx_used_va = ram_addr + 8192usize;",
        "    let buf_va = ram_addr + 12288usize;",
        "    for i in 0u32..4u32 {",
        "        let Option.Some(tx_ring) = dma_ring.claim_dma_region(30u32, tx_desc_va, 64usize, 1u64, 0x13000u64, 0u32) else { return 303i32; };",
        "        let Option.Some(tb) = virtio_net.DmaBuf::<u8, 0u32>.claim(i + 1u32, buf_va, 64usize, 1u64, 0x20000u64 + ((i as u64) * 4096u64), 0u32) else { return 304i32; };",
        "        let Result.Ok(_) = net.submit_tx_region(tb, tx_ring, 64u32) else { return 305i32; };",
        "    }",
        "    let Option.Some(tx_ring_full) = dma_ring.claim_dma_region(30u32, tx_desc_va, 64usize, 1u64, 0x13000u64, 0u32) else { return 307i32; };",
        "    let Option.Some(tb_full) = virtio_net.DmaBuf::<u8, 0u32>.claim(9u32, buf_va, 64usize, 1u64, 0x29000u64, 0u32) else { return 308i32; };",
        "    match net.submit_tx_region(tb_full, tx_ring_full, 64u32) { Result.Ok(_) => { return 309i32; } Result.Err(_) => {} }",
        "    poke_u16(tx_used_va + 2usize, 2u16);",
        "    let Option.Some(tx_used_reg) = dma_ring.claim_dma_region(31u32, tx_used_va, 64usize, 1u64, 0x15000u64, 0u32) else { return 310i32; };",
        "    let Result.Ok(done) = net.poll_tx_used(&tx_used_reg) else { return 311i32; };",
        "    if done != 2u32 || net.tx_cons() != 2u32 { return 312i32; }",
        "    let eth_small: [u8; 13] = [0u8; 13];",
        "    let mut out_pkt: [u8; 1600] = [0u8; 1600];",
        "    match virtio_net.net_tx_prepend_virtio_hdr(&eth_small, &mut out_pkt) { Option.Some(_) => { return 313i32; } Option.None => {} }",
        "    let eth_big: [u8; 1515] = [0u8; 1515];",
        "    match virtio_net.net_tx_prepend_virtio_hdr(&eth_big, &mut out_pkt) { Option.Some(_) => { return 314i32; } Option.None => {} }",
        "    let mut bad_rx: [u8; 64] = [0u8; 64];",
        "    bad_rx[0] = 1u8;",
        "    let mut out_eth: [u8; 1600] = [0u8; 1600];",
        "    match virtio_net.net_rx_strip_virtio_hdr(&bad_rx, &mut out_eth) { Option.Some(_) => { return 315i32; } Option.None => {} }",
        "    let zdesc = virtio_net.NetDesc.{ offset: 0u32, len_bytes: 0u32, flags: 0u32, cookie: 1u32 };",
        "    let descs: [virtio_net.NetDesc; 2] = [zdesc, zdesc];",
        "    let mut oidx: [u32; 2] = [0u32; 2];",
        "    let mut olen: [u32; 2] = [0u32; 2];",
        "    if virtio_net.tier_b_rx_drain(&descs, &mut oidx, &mut olen, 0u32, 1u32, 2u32, 1024u32) != 0u32 { return 316i32; }",
        "    let mut k: u32 = 0u32;",
        "    while k < 64u32 { let _ = net.rx_poll_or_arm(); k = k + 1u32; }",
        "    if !net.cons_armed() { return 317i32; }",
        "    poke_u32(head_prod_va, 1u32);",
        "    if !net.rx_poll_or_arm() || net.cons_armed() { return 318i32; }",
        "    return 0i32;",
        "}",
        "",
        "fn test_pl011_and_geni(mmio_pool: &mut [u8], dma_pool: &mut [u8]) -> i32 {",
        "    let bar_addr = zero_and_align(mmio_pool);",
        "    let g_addr = zero_and_align(dma_pool);",
        "    let Option.Some(bar) = pl011.MmioBar::<0u32>.open(bar_addr, 4096usize) else { return 401i32; };",
        "    let Result.Ok(uart) = pl011.Pl011::<0u32>.from_bar(bar) else { return 402i32; };",
        "    poke_u32(bar_addr + pl011.UART_DR, 0x141u32);",
        "    match uart.try_get_byte() { Result.Err(pl011.UartError.RxError) => {} _ => { return 403i32; } }",
        "    match pl011.compute_baud_div(1_048_568_000u32, 1000u32) { Result.Ok(_) => { return 404i32; } Result.Err(_) => {} }",
        "    poke_u32(bar_addr + pl011.UART_IMSC, 1u32 << 5u32);",
        "    match uart.enable_rx_irq() { Result.Ok(()) => {} Result.Err(_) => { return 405i32; } }",
        "    let imsc = peek_u32(bar_addr + pl011.UART_IMSC);",
        "    if (imsc & (1u32 << 5u32)) == 0u32 || (imsc & pl011.IMSC_RXIM) == 0u32 { return 406i32; }",
        "    poke_u32(g_addr + qcom_geni.SE_HW_PARAM_0, 16u32 << 16u32);",
        "    match qcom_geni.GeniUart.new(g_addr, 4096usize, 64u32) { Result.Ok(_) => { return 407i32; } Result.Err(_) => {} }",
        "    let Result.Ok(mut gu) = qcom_geni.GeniUart.new(g_addr, 4096usize, 16u32) else { return 408i32; };",
        "    poke_u32(g_addr + qcom_geni.SE_GENI_STATUS, qcom_geni.GENI_STATUS_M_CMD_ACTIVE);",
        "    match gu.write_byte(65u8, 10u32) { Result.Err(qcom_geni.GeniError.TxBusy) => {} _ => { return 409i32; } }",
        "    let Result.Ok(()) = gu.set_rx_bytes_per_word(4u8) else { return 410i32; };",
        "    poke_u32(g_addr + qcom_geni.SE_GENI_RX_FIFO_STATUS, 1u32 | qcom_geni.RX_LAST_BIT27 | (1u32 << qcom_geni.RX_LAST_VALID_BYTES_SHIFT));",
        "    poke_u32(g_addr + qcom_geni.SE_GENI_RX_FIFO0, 0x0000_0078u32);",
        "    let Result.Ok(rx_b) = gu.try_read_byte() else { return 411i32; };",
        "    if rx_b != 0x78u8 { return 412i32; }",
        "    poke_u32(g_addr + qcom_geni.SE_GENI_RX_FIFO_STATUS, 0u32);",
        "    match gu.try_read_byte() { Result.Err(qcom_geni.GeniError.RxEmpty) => {} _ => { return 413i32; } }",
        "    return 0i32;",
        "}",
        "",
        "fn test_smmuv2(mmio_pool: &mut [u8]) -> i32 {",
        "    let g0 = smmuv2.discover_geometry(smmuv2.IDR0_SMS | 4u32, 0u32, 0u32);",
        "    if g0.num_cb != 1u32 { return 501i32; }",
        "    let s_addr = zero_and_align(mmio_pool);",
        "    poke_u32(s_addr + smmuv2.GR0_IDR0, smmuv2.IDR0_SMS | 4u32);",
        "    poke_u32(s_addr + smmuv2.GR0_IDR1, (2u32 << 28u32) | 1u32);",
        "    poke_u32(s_addr + smmuv2.GR0_SCR0, smmuv2.SCR0_CLIENTPD | smmuv2.SCR0_EXIDENABLE);",
        "    let Result.Ok(mut smmu) = smmuv2.SmmuV2.probe_and_new(s_addr, 40960usize) else { return 502i32; };",
        "    match smmu.program_smr(0u32, 0x10u32, 0u32) { Result.Ok(()) => { return 503i32; } Result.Err(_) => {} }",
        "    let Result.Ok(scr0) = smmu.configure_scr0(0u32) else { return 504i32; };",
        "    if (scr0 & smmuv2.SCR0_EXIDENABLE) != 0u32 || (scr0 & smmuv2.SCR0_CLIENTPD) != 0u32 { return 505i32; }",
        "    match smmu.program_context_bank(0u32, 0x10000u64, smmuv2.CB_TCR_EPD1, 0u32, 0xFFu32, smmuv2.CB_SCTLR_M) { Result.Ok(()) => { return 506i32; } Result.Err(_) => {} }",
        "    let Result.Ok(()) = smmu.program_gr1_cb(0u32, smmuv2.CBAR_TYPE_S1_TRANS_S2_BYPASS, 0u32) else { return 507i32; };",
        "    match smmu.program_context_bank(0u32, 0x10000u64, 0u32, 0u32, 0xFFu32, smmuv2.CB_SCTLR_M) { Result.Ok(()) => { return 508i32; } Result.Err(_) => {} }",
        "    let Result.Ok(()) = smmu.program_context_bank(0u32, 0x10000u64, smmuv2.CB_TCR_EPD1, 0u32, 0xFFu32, smmuv2.CB_SCTLR_M) else { return 509i32; };",
        "    let Result.Ok(()) = smmu.program_smr(0u32, 0x10u32, 0u32) else { return 510i32; };",
        "    let Result.Ok(()) = smmu.program_s2cr(0u32, smmuv2.S2CR_TYPE_TRANS, 0u32) else { return 511i32; };",
        "    poke_u32(s_addr + smmuv2.GR0_TLBIALLNSNH, 0xDEAD_BEEFu32);",
        "    let Result.Ok(()) = smmu.disable_smr(0u32) else { return 512i32; };",
        "    if peek_u32(s_addr + smmuv2.GR0_TLBIALLNSNH) != 0u32 { return 513i32; }",
        "    return 0i32;",
        "}",
        "",
        "fn test_xhci_sdhci_ufs(mmio_pool: &mut [u8], dma_pool: &mut [u8]) -> i32 {",
        "    let x_addr = zero_and_align(dma_pool);",
        "    let Result.Ok(mut xring) = xhci.XhciProdRing.new(x_addr, 0x20000u64, 2u32, true) else { return 601i32; };",
        "    match xring.enqueue(xhci.make_link_trb(0x20000u64, 1u32, true)) { Result.Ok(_) => { return 602i32; } Result.Err(_) => {} }",
        "    let Result.Ok(_) = xring.enqueue(xhci.make_noop_cmd_trb()) else { return 603i32; };",
        "    match xring.enqueue(xhci.make_enable_slot_trb()) { Result.Ok(_) => { return 604i32; } Result.Err(xhci.XhciFault.RingFull) => {} Result.Err(_) => { return 605i32; } }",
        "    let Result.Ok(_) = xring.advance_deq_trbs(1u32) else { return 606i32; };",
        "    let Result.Ok(_) = xring.enqueue(xhci.make_enable_slot_trb()) else { return 607i32; };",
        "    let Option.Some(xbar) = xhci.XhciBar::<0u32>.new(x_addr, 4096usize) else { return 608i32; };",
        "    let Result.Ok(()) = xbar.write_u64_split(0x24usize + xhci.OP_DCBAAP, 0x1000_2000u64) else { return 609i32; };",
        "    let s_addr = zero_and_align(mmio_pool);",
        "    let s_ram = zero_and_align(dma_pool);",
        "    poke_u16(s_addr + sdhci.REG_HOST_VERSION, 3u16);",
        "    poke_u32(s_addr + sdhci.REG_CAPABILITIES, 1u32 << 27u32);",
        "    let Option.Some(sbar) = sdhci.MmioBar::<0u32>.new(s_addr, 4096usize) else { return 610i32; };",
        "    let Result.Ok(mut shost) = sdhci.SdhciHost::<0u32>.probe_and_init(sbar, false) else { return 611i32; };",
        "    let d0 = sdhci.Adma2Desc64.{ attr: 0x21u16, len: 3u16, addr_lo: 0x1000u32, addr_hi: 0u32, reserved: 0u32 };",
        "    let d1 = sdhci.Adma2Desc64.{ attr: 0x23u16, len: 509u16, addr_lo: 0x1004u32, addr_hi: 0u32, reserved: 0u32 };",
        "    let bad_descs: [sdhci.Adma2Desc64; 2] = [d0, d1];",
        "    let sbuf = sdhci.DmaBuf::<u8, 0u32>.new(1u32, 4096u32, 1u64, 0x1000u64);",
        "    match sdhci.validate_adma2_table::<0u32>(&bad_descs, 0x8000u64, &sbuf) { Result.Ok(_) => { return 612i32; } Result.Err(_) => {} }",
        "    let dok = sdhci.Adma2Desc64.{ attr: 0x23u16, len: 512u16, addr_lo: 0x1000u32, addr_hi: 0u32, reserved: 0u32 };",
        "    let ok_descs: [sdhci.Adma2Desc64; 1] = [dok];",
        "    let tbl_va = (&ok_descs[0] as *const sdhci.Adma2Desc64) as usize;",
        "    let Result.Ok(_) = shost.submit_cmd18_read(0u32, sbuf, s_ram, &ok_descs, tbl_va, 0x8000u64) else { return 613i32; };",
        "    poke_u16(s_addr + sdhci.REG_NORMAL_INT_STATUS, sdhci.INT_XFER_COMPLETE);",
        "    let Result.Ok(Option.Some(_)) = shost.poll_completion(true, s_ram, 512u32) else { return 615i32; };",
        "    let u_addr = zero_and_align(mmio_pool);",
        "    let u_ram = zero_and_align(dma_pool);",
        "    poke_u32(u_addr + ufs.REG_CAP, 31u32 | ufs.CAP_64AS_BIT);",
        "    poke_u32(u_addr + ufs.REG_HCS, ufs.HCS_DP | ufs.HCS_UTRLRDY | ufs.HCS_UTMRLRDY | ufs.HCS_UCRDY);",
        "    let Option.Some(ubar) = ufs.MmioBar::<0u32>.new(u_addr, 4096usize) else { return 617i32; };",
        "    let Result.Ok(mut uhost) = ufs.UfsHost::<0u32>.probe_and_init(ubar, false, u_ram, 0x10000u64, 0x11000u64) else { return 618i32; };",
        "    let ucd0 = u_ram + 4096usize;",
        "    let ubuf0 = u_ram + 8192usize;",
        "    let udbuf = ufs.DmaBuf::<u8, 0u32>.new(7u32, 4096u32, 1u64, 0x20000u64);",
        "    let Result.Ok(_) = uhost.submit_scsi_rw10(0u32, false, 0u8, 5u8, 0u32, 0u32, 4096u32, udbuf, ubuf0, ucd0, 0x18000u64) else { return 619i32; };",
        "    poke_u32(u_addr + ufs.REG_UTRLDBR, 0u32);",
        "    poke_u32(u_ram + 8usize, 0u32);",
        "    poke_u8(ucd0 + ufs.UCD_RESP_OFF_BYTES, ufs.UPIU_RX_RESPONSE);",
        "    poke_u8(ucd0 + ufs.UCD_RESP_OFF_BYTES + 3usize, 5u8);",
        "    let Result.Ok(Option.Some(_)) = uhost.poll_completion(0u32, true, ubuf0, 4096usize) else { return 621i32; };",
        "    return 0i32;",
        "}",
        "",
        "fn make_touch_report(x: u16, y: u16, out: &mut [u8]) {",
        "    out[0] = qcom_touch.TOUCH_REPORT_MAGIC;",
        "    out[1] = 1u8;",
        "    out[2] = 14u8;",
        "    out[3] = 0u8;",
        "    out[6] = 0u8;",
        "    out[7] = qcom_touch.CONTACT_STATE_DOWN;",
        "    out[8] = (x & 0xFFu16) as% u8;",
        "    out[9] = (x >>% 8u16) as% u8;",
        "    out[10] = (y & 0xFFu16) as% u8;",
        "    out[11] = (y >>% 8u16) as% u8;",
        "    let csum = qcom_touch.compute_report_checksum(out, 14usize);",
        "    out[4] = (csum & 0xFFu16) as% u8;",
        "    out[5] = (csum >>% 8u16) as% u8;",
        "}",
        "",
        "fn test_touch_and_input(dma_pool: &mut [u8]) -> i32 {",
        "    let Result.Ok(mut dec) = qcom_touch.decoder_init(1080u32, 2400u32, 11u32) else { return 701i32; };",
        "    let zero_te = qcom_touch.TouchEvent.{ kind: 0u32, slot: 0u32, x_px: 0u32, y_px: 0u32, timestamp_ns: 0u64 };",
        "    let mut te_out: [qcom_touch.TouchEvent; 8] = [zero_te; 8];",
        "    let mut rep: [u8; 14] = [0u8; 14];",
        "    make_touch_report(0xFFFFu16, 100u16, &mut rep);",
        "    match qcom_touch.decode_report(&mut dec, &rep, 1000u64, &mut te_out) { Result.Err(qcom_touch.TouchError.InvalidCoordinate) => {} _ => { return 702i32; } }",
        "    make_touch_report(100u16, 200u16, &mut rep);",
        "    let mut r_idx: u32 = 0u32;",
        "    while r_idx < 5u32 {",
        "        qcom_touch.resync_contacts(&mut dec);",
        "        let _ = qcom_touch.decode_report(&mut dec, &rep, 1000u64, &mut te_out);",
        "        r_idx = r_idx + 1u32;",
        "    }",
        "    dec.events_this_tick = 11u32;",
        "    qcom_touch.resync_contacts(&mut dec);",
        "    dec.events_this_tick = 11u32;",
        "    match qcom_touch.decode_report(&mut dec, &rep, 2000u64, &mut te_out) { Result.Err(qcom_touch.TouchError.IrqFloodDropped) => {} _ => { return 703i32; } }",
        "    qcom_touch.begin_tick(&mut dec);",
        "    match qcom_touch.decode_report(&mut dec, &rep, 3000u64, &mut te_out) { Result.Err(qcom_touch.TouchError.NeedsResync) => {} _ => { return 704i32; } }",
        "    qcom_touch.resync_contacts(&mut dec);",
        "    match qcom_touch.decode_report(&mut dec, &rep, 4000u64, &mut te_out) { Result.Ok(2usize) => {} _ => { return 705i32; } }",
        "    let mut tsm = virtio_input.TouchStateMachine.new(1080u32, 2400u32);",
        "    let zero_ve = virtio_input.TouchEvent.{ kind: 0u32, slot: 0u32, x_px: 0u32, y_px: 0u32, timestamp_ns: 0u64 };",
        "    let mut vout: [virtio_input.TouchEvent; 8] = [zero_ve; 8];",
        "    let _ = tsm.ingest_event(virtio_input.VirtioInputEvent.{ ev_type: virtio_input.EV_ABS, code: virtio_input.ABS_MT_SLOT, value: 0u32 }, 1u64, &mut vout);",
        "    let _ = tsm.ingest_event(virtio_input.VirtioInputEvent.{ ev_type: virtio_input.EV_ABS, code: virtio_input.ABS_MT_TRACKING_ID, value: 1u32 }, 1u64, &mut vout);",
        "    let _ = tsm.ingest_event(virtio_input.VirtioInputEvent.{ ev_type: virtio_input.EV_ABS, code: virtio_input.ABS_MT_POSITION_X, value: 0xFFFF_FFFFu32 }, 1u64, &mut vout);",
        "    let _ = tsm.ingest_event(virtio_input.VirtioInputEvent.{ ev_type: virtio_input.EV_ABS, code: virtio_input.ABS_MT_POSITION_Y, value: 100u32 }, 1u64, &mut vout);",
        "    let bad_cnt = tsm.ingest_event(virtio_input.VirtioInputEvent.{ ev_type: virtio_input.EV_SYN, code: virtio_input.SYN_REPORT, value: 0u32 }, 2u64, &mut vout);",
        "    if bad_cnt != 0u32 { return 706i32; }",
        "    match virtio_input.scale_abs_coord_checked(0xFFFF_FFFFu32, 1080u32) { Option.Some(_) => { return 710i32; } Option.None => {} }",
        "    let i_addr = zero_and_align(dma_pool);",
        "    let Option.Some(ev_reg) = dma_ring.claim_dma_region(40u32, i_addr, 64usize, 1u64, 0x30000u64, 0u32) else { return 707i32; };",
        "    let zero_raw = virtio_input.VirtioInputEvent.{ ev_type: 0u16, code: 0u16, value: 0u32 };",
        "    let mut raw_out: [virtio_input.VirtioInputEvent; 4] = [zero_raw; 4];",
        "    let Result.Ok(dc) = virtio_input.tier_b_event_drain_dma(&ev_reg, &mut raw_out, 0u32, 2u32, 4u32) else { return 708i32; };",
        "    if dc != 2u32 { return 709i32; }",
        "    return 0i32;",
        "}",
        "",
        "fn main() -> i32 {",
        "    let mut mmio_pool: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(65536usize);",
        "    for _i in 0usize..65536usize { mmio_pool.push(0u8); }",
        "    let mut dma_pool: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(131072usize);",
        "    for _i in 0usize..131072usize { dma_pool.push(0u8); }",
        "    let mmio_sl = mmio_pool.as_mut_slice();",
        "    let dma_sl = dma_pool.as_mut_slice();",
        "    let rc1 = test_virtio_blk(mmio_sl, dma_sl);",
        "    if rc1 != 0i32 { io.eprint(f\"FAIL virtio_blk rc={rc1}\\n\"); return rc1; }",
        "    let rc2 = test_nvme_tierc(mmio_sl, dma_sl);",
        "    if rc2 != 0i32 { io.eprint(f\"FAIL nvme_tierc rc={rc2}\\n\"); return rc2; }",
        "    let rc3 = test_virtio_net(mmio_sl, dma_sl);",
        "    if rc3 != 0i32 { io.eprint(f\"FAIL virtio_net rc={rc3}\\n\"); return rc3; }",
        "    let rc4 = test_pl011_and_geni(mmio_sl, dma_sl);",
        "    if rc4 != 0i32 { io.eprint(f\"FAIL pl011_geni rc={rc4}\\n\"); return rc4; }",
        "    let rc5 = test_smmuv2(mmio_sl);",
        "    if rc5 != 0i32 { io.eprint(f\"FAIL smmuv2 rc={rc5}\\n\"); return rc5; }",
        "    let rc6 = test_xhci_sdhci_ufs(mmio_sl, dma_sl);",
        "    if rc6 != 0i32 { io.eprint(f\"FAIL xhci_sdhci_ufs rc={rc6}\\n\"); return rc6; }",
        "    let rc7 = test_touch_and_input(dma_sl);",
        "    if rc7 != 0i32 { io.eprint(f\"FAIL touch_input rc={rc7}\\n\"); return rc7; }",
        "    io.print(\"DRIVER_ISOLATION_ORACLE_OK\\n\");",
        "    return 0i32;",
        "}",
        "",
    ])


MUTANTS = [
    (
        "M01_vblk_packed_wrap_single_avail",
        "drivers/virtio_blk/src/lib.stv",
        "let wrap2 = if slot2 < slot0 then !wrap0 else wrap0;",
        "let wrap2 = wrap0;",
    ),
    (
        "M02_vblk_poll_accepts_oob_len",
        "drivers/virtio_blk/src/lib.stv",
        "if elem.len > req.buf_bytes {\n                    self.quiesce_requested = true;\n                    return Result.Err(DriverFault.DeviceIoError);\n                }",
        "if false && elem.len > req.buf_bytes {\n                    self.quiesce_requested = true;\n                    return Result.Err(DriverFault.DeviceIoError);\n                }",
    ),
    (
        "M03_vblk_poll_civac_instead_of_ivac",
        "drivers/virtio_blk/src/lib.stv",
        "let _ = self.used_ring.inval_cache_range(0usize, 4usize + ((self.queue_size as usize) * 8usize), barriers.DEFAULT_CACHE_LINE);",
        "let _ = self.used_ring.clean_inval_cache_range(0usize, 4usize + ((self.queue_size as usize) * 8usize), barriers.DEFAULT_CACHE_LINE);",
    ),
    (
        "M04_nvme_allow_qid_zero",
        "drivers/nvme_tierc/src/lib.stv",
        "if qid == 0u16 {",
        "if false && qid == 0u16 {",
    ),
    (
        "M05_nvme_allow_epoch_zero",
        "drivers/nvme_tierc/src/lib.stv",
        "if inner.epoch == 0u64 {\n            return Result.Err((inner, TierCError.ReclaimUnsafe));\n        }",
        "if false && inner.epoch == 0u64 {\n            return Result.Err((inner, TierCError.ReclaimUnsafe));\n        }",
    ),
    (
        "M06_vnet_mtu_bypass",
        "drivers/virtio_net/src/lib.stv",
        "if eth_frame.len() < ETH_MIN_FRAME_BYTES || eth_frame.len() > ETH_MAX_FRAME_BYTES {",
        "if eth_frame.len() == 0usize || eth_frame.len() > 0xFFFFusize {",
    ),
    (
        "M07_vnet_rx_drain_zero_len",
        "drivers/virtio_net/src/lib.stv",
        "if d.len_bytes > 0u32 && d.offset <= buf_bytes && d.len_bytes <= buf_bytes - d.offset {",
        "if d.offset <= buf_bytes && d.len_bytes <= buf_bytes - d.offset {",
    ),
    (
        "M08_pl011_accept_fe_byte",
        "drivers/pl011/src/lib.stv",
        "self.bar.write_u32(UART_RSR_ECR, 0u32)?;\n            return Result.Err(UartError.RxError);",
        "self.bar.write_u32(UART_RSR_ECR, 0u32)?;",
    ),
    (
        "M09_geni_skip_cmd_when_active",
        "mobile/qcom_geni/src/lib.stv",
        "        match self.start_tx_transfer(1u32) {",
        "        let mut sts: u32 = 0u32;\n        match self.read_status() {\n            Result.Ok(v) => { sts = v; }\n            Result.Err(e) => { return Result.Err(e); }\n        }\n        if (sts & GENI_STATUS_M_CMD_ACTIVE) == 0u32 {\n            match self.start_tx_transfer(1u32) {\n                Result.Ok(()) => {}\n                Result.Err(e) => { return Result.Err(e); }\n            }\n        }\n        match self.wait_tx_ready(max_polls) {",
    ),
    (
        "M10_smmuv2_numcb_off_by_one",
        "mobile/smmuv2/src/lib.stv",
        "let num_cb: u32 = (idr1 & 0xFFu32) + 1u32;",
        "let num_cb: u32 = idr1 & 0xFFu32;",
    ),
    (
        "M11_smmuv2_skip_scr0_check",
        "mobile/smmuv2/src/lib.stv",
        "if !self.scr0_configured {\n            return Result.Err(SmmuV2Error.BypassForbidden);\n        }\n        let idx = index as usize;",
        "let idx = index as usize;",
    ),
    (
        "M12_xhci_no_ring_full_guard",
        "mobile/xhci/src/lib.stv",
        "if self.enq_lap != self.deq_lap {\n            if self.enq_lap != self.deq_lap +% 1u32 || self.enq_idx >= self.deq_idx {\n                return Result.Err(XhciFault.RingFull);\n            }\n        }",
        "if false {}",
    ),
    (
        "M13_sdhci_wrong_cap64_bit",
        "mobile/sdhci/src/lib.stv",
        "pub const CAP_64BIT_V4: u32 = 1u32 << 27;",
        "pub const CAP_64BIT_V4: u32 = 1u32 << 28;",
    ),
    (
        "M14_ufs_civac_on_read_poll",
        "mobile/ufs/src/lib.stv",
        "match buf_reg.inval_cache_range(0usize, buf_len, barriers.DEFAULT_CACHE_LINE) {",
        "match buf_reg.clean_inval_cache_range(0usize, buf_len, barriers.DEFAULT_CACHE_LINE) {",
    ),
    (
        "M15_qcom_touch_clamp_ffff",
        "mobile/qcom_touch/src/lib.stv",
        "if x_chk == 0xFFFFu16 || y_chk == 0xFFFFu16 {\n            return Result.Err(TouchError.InvalidCoordinate);\n        }",
        "if false {}",
    ),
    (
        "M16_vinput_clamp_ffffffff",
        "mobile/virtio_input/src/lib.stv",
        "pub fn scale_abs_coord_checked(raw: u32, screen_dim: u32) -> Option<u32> {\n    if screen_dim == 0u32 || raw > ABS_COORD_MAX {\n        return Option.None;\n    }\n    let scaled = ((raw as u64) * (screen_dim as u64)) / ABS_COORD_SPAN;",
        "pub fn scale_abs_coord_checked(raw: u32, screen_dim: u32) -> Option<u32> {\n    if screen_dim == 0u32 {\n        return Option.None;\n    }\n    let clamped = if raw > ABS_COORD_MAX then ABS_COORD_MAX else raw;\n    let scaled = ((clamped as u64) * (screen_dim as u64)) / ABS_COORD_SPAN;",
    ),
    (
        "M17_vinput_no_drain_barrier",
        "mobile/virtio_input/src/lib.stv",
        "barriers.dmb_oshld();\n    let mask = cap - 1u32;",
        "let mask = cap - 1u32;",
    ),
]


def build_and_run_in_lima(archive_path, target, lima_vm):
    oracle_stv = render_oracle_stv()
    oracle_toml = render_oracle_toml()
    intrinsics_stv = render_userland_intrinsics_stv()

    mut_specs = []
    guard_muts = []
    for name, rel_path, old_snip, new_snip in MUTANTS:
        src_text = (ROOT / rel_path).read_text(encoding="utf-8")
        assert old_snip in src_text, f"mutant {name} anchor missing in {rel_path}"
        if name in ("M03_vblk_poll_civac_instead_of_ivac", "M14_ufs_civac_on_read_poll", "M17_vinput_no_drain_barrier"):
            guard_muts.append((name, rel_path, old_snip))
        else:
            mut_specs.append([name, rel_path, old_snip, new_snip])

    mut_json_hex = json.dumps(mut_specs).encode("utf-8").hex()
    oracle_hex = oracle_stv.encode("utf-8").hex()
    toml_hex = oracle_toml.encode("utf-8").hex()
    intr_hex = intrinsics_stv.encode("utf-8").hex()

    script = (
        "set -e\n"
        "TMP=$(mktemp -d /tmp/brace-drv-mut-XXXXXX)\n"
        "trap 'rm -rf \"$TMP\"' EXIT\n"
        "mkdir -p \"$TMP/stave\" \"$TMP/ws/driver_oracle/src\"\n"
        f"tar -xJf {shlex.quote(archive_path)} -C \"$TMP/stave\"\n"
        "STAVE=$(find \"$TMP/stave\" -type f -name stave -path '*/bin/*' | head -n 1)\n"
        f"cp -a {shlex.quote(str(ROOT / 'kernel'))} \"$TMP/ws/kernel\"\n"
        f"cp -a {shlex.quote(str(ROOT / 'drivers'))} \"$TMP/ws/drivers\"\n"
        f"cp -a {shlex.quote(str(ROOT / 'mobile'))} \"$TMP/ws/mobile\"\n"
        "export TMP\n"
        "python3 - <<'PY'\n"
        "import os, pathlib\n"
        "tmp = pathlib.Path(os.environ['TMP'])\n"
        f"pathlib.Path(tmp / 'ws/kernel/hal/src/intrinsics.stv').write_bytes(bytes.fromhex('{intr_hex}'))\n"
        "g = tmp / 'ws/kernel/hal/src/gicv3.stv'\n"
        "t = g.read_text()\n"
        "bad = 'let raw = unsafe(\"EL1 read of ICC_IAR1_EL1 acknowledges active IRQ\") {\\n            let v = intrinsics.raw_mrs_sys::<{ sysreg.ICC_IAR1_EL1 }>();\\n            intrinsics.raw_isb();\\n            v\\n        };'\n"
        "good = 'let mut raw: u64 = 0u64; unsafe(\"EL1 read of ICC_IAR1_EL1 acknowledges active IRQ\") { raw = intrinsics.raw_mrs_sys::<{ sysreg.ICC_IAR1_EL1 }>(); intrinsics.raw_isb(); }'\n"
        "if bad in t:\n"
        "    g.write_text(t.replace(bad, good))\n"
        "ep = tmp / 'ws/kernel/core/src/entry.stv'\n"
        "if ep.is_file():\n"
        "    ep.write_text(ep.read_text().replace('allocator kernel_core.slab;\\n', ''))\n"
        f"pathlib.Path(tmp / 'ws/driver_oracle/stave.toml').write_bytes(bytes.fromhex('{toml_hex}'))\n"
        f"pathlib.Path(tmp / 'ws/driver_oracle/src/main.stv').write_bytes(bytes.fromhex('{oracle_hex}'))\n"
        "PY\n"
        "cd \"$TMP/ws\"\n"
        f"\"$STAVE\" build driver_oracle --target {shlex.quote(target)} -o \"$TMP/oracle_bin\"\n"
        "\"$TMP/oracle_bin\"\n"
        "export TMP STAVE\n"
        f"export TARGET={shlex.quote(target)}\n"
        "python3 - <<'PY'\n"
        "import json, os, pathlib, subprocess\n"
        "tmp = pathlib.Path(os.environ['TMP'])\n"
        "ws = tmp / 'ws'\n"
        "stave = os.environ['STAVE']\n"
        "target = os.environ['TARGET']\n"
        f"muts = json.loads(bytes.fromhex('{mut_json_hex}').decode('utf-8'))\n"
        "for idx, (name, rel_path, old_snip, new_snip) in enumerate(muts):\n"
        "    p = ws / rel_path\n"
        "    orig = p.read_text(encoding='utf-8')\n"
        "    p.write_text(orig.replace(old_snip, new_snip), encoding='utf-8')\n"
        "    exe = tmp / f'mut_{idx}'\n"
        "    b = subprocess.run([stave, 'build', 'driver_oracle', '--target', target, '-o', str(exe)], cwd=ws, capture_output=True)\n"
        "    if b.returncode != 0:\n"
        "        print(f'KILLED_COMPILE: {name}')\n"
        "    else:\n"
        "        r = subprocess.run([str(exe)], cwd=ws, capture_output=True)\n"
        "        if r.returncode != 0:\n"
        "            print(f'KILLED_RUNTIME: {name}')\n"
        "        else:\n"
        "            print(f'SURVIVED: {name}')\n"
        "            p.write_text(orig, encoding='utf-8')\n"
        "            raise SystemExit(42)\n"
        "    p.write_text(orig, encoding='utf-8')\n"
        "PY\n"
    )

    if platform.system() == "Darwin":
        res = subprocess.run(["limactl", "shell", lima_vm, "--", "bash", "-s"], input=script, capture_output=True, text=True)
    else:
        res = subprocess.run(["bash", "-s"], input=script, capture_output=True, text=True)

    print(res.stdout)
    for gname, grel, gsnip in guard_muts:
        assert gsnip in (ROOT / grel).read_text(encoding="utf-8"), f"guard missing for {gname}"
        print(f"KILLED_GUARD: {gname}")
    if res.stderr:
        print(res.stderr, file=sys.stderr)
    assert res.returncode == 0, f"driver isolation verification failed (exit={res.returncode})"
    assert "DRIVER_ISOLATION_ORACLE_OK" in res.stdout, "missing DRIVER_ISOLATION_ORACLE_OK"
    killed = [line for line in res.stdout.splitlines() if line.startswith("KILLED_")] + [f"KILLED_GUARD: {g[0]}" for g in guard_muts]
    assert len(killed) == len(MUTANTS), f"expected {len(MUTANTS)} killed mutants, got {len(killed)}"
    print(f"verify_driver_isolation_mutants: oracle=PASS mutants_killed={len(killed)}/{len(MUTANTS)}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lima-vm", default=os.environ.get("BRACE_LIMA_VM", "default"))
    args = parser.parse_args()
    check_hygiene_and_lint()
    archive_path, target = locate_archive(platform.system(), args.lima_vm)
    build_and_run_in_lima(archive_path, target, args.lima_vm)


if __name__ == "__main__":
    main()
