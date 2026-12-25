import os
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
PROBE_S = os.path.join(BASE_DIR, "probe.S")
LINK_LD = os.path.join(BASE_DIR, "link.ld")
def find_tool(env_name, candidates):
    override = os.environ.get(env_name)
    if override:
        return override
    search_path = os.pathsep.join([
        os.environ.get("PATH", ""),
        "/opt/homebrew/opt/llvm/bin",
        "/opt/homebrew/bin",
        "/usr/local/bin",
        "/usr/bin",
    ])
    for name in candidates:
        found = shutil.which(name, path=search_path)
        if found:
            return found
    raise RuntimeError(f"Required tool not found ({env_name}): tried {candidates}")


CLANG = find_tool("CLANG", ["clang"])
LD_LLD = find_tool("LLD", ["ld.lld"])
QEMU = find_tool("QEMU", ["qemu-system-aarch64"])

RAM_BASE = 0x40000000
RAM_SIZE = 256 * 1024 * 1024
RAM_END = RAM_BASE + RAM_SIZE
FB_BASE = 0x44000000
FB_SIZE = 1080 * 2400 * 4

sys.path.insert(0, BASE_DIR)
import make_bootimg

EXPECTED_BEACONS = [
    "CLRBHB_VAL=",
    "ARMV92_PARITY_OK",
    "STAGE1_WX_OK",
    "MTE_TAG_FAULT_CONTAINED_OK",
    "RAMFB_FWCFG_DMA_OK",
    "UFS_UFSHCI_READY_OK",
    "SDHCI_CTRL_READY_OK",
    "XHCI_CTRL_READY_OK",
    "VIRTIO_TABLET_READY_OK",
    "VIRTIO_NET_PCIE_OK",
    "SMMUV3_DMA_ABORT_OK",
    "SMMUV3_BYPASS_OFF_OK",
    "ALL_VPHONE_CHECKS_PASSED",
]

FORBIDDEN_MARKERS = [
    "FAIL_",
    "UNEXPECTED_EXC",
]


def verify_elf_wx(elf_path):
    with open(elf_path, "rb") as f:
        data = f.read()
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise RuntimeError("not a 64-bit little-endian ELF")
    e_phoff = struct.unpack_from("<Q", data, 32)[0]
    e_phentsize, e_phnum = struct.unpack_from("<HH", data, 54)
    load_segs = []
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags = struct.unpack_from("<II", data, off)
        p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = struct.unpack_from(
            "<6Q", data, off + 8
        )
        if p_type == 1:
            if (p_flags & 2) and (p_flags & 1):
                raise RuntimeError(f"W^X violation in PT_LOAD {i}: flags={p_flags:#x}")
            if p_memsz < p_filesz:
                raise RuntimeError(
                    f"PT_LOAD {i} memsz {p_memsz:#x} < filesz {p_filesz:#x}"
                )
            if p_align != 0 and (p_offset % p_align) != (p_vaddr % p_align):
                raise RuntimeError(
                    f"PT_LOAD {i} alignment mismatch: offset={p_offset:#x} vaddr={p_vaddr:#x} align={p_align:#x}"
                )
            if p_offset + p_filesz > len(data):
                raise RuntimeError(f"PT_LOAD {i} extends past EOF")
            load_segs.append((i, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align))

    expected_flags = [0x5, 0x4, 0x6]
    actual_flags = [s[1] for s in load_segs]
    if actual_flags != expected_flags:
        raise RuntimeError(
            f"expected PT_LOAD flags {[hex(x) for x in expected_flags]}, got {[hex(x) for x in actual_flags]}"
        )

    by_pa = sorted(load_segs, key=lambda s: s[4])
    for a, b in zip(by_pa, by_pa[1:]):
        if a[4] + a[6] > b[4]:
            raise RuntimeError(
                f"PT_LOAD PA overlap: seg {a[0]} [{a[4]:#x}, {a[4] + a[6]:#x}) vs seg {b[0]} [{b[4]:#x}, ...)"
            )
    by_va = sorted(load_segs, key=lambda s: s[3])
    for a, b in zip(by_va, by_va[1:]):
        if a[3] + a[6] > b[3]:
            raise RuntimeError(
                f"PT_LOAD VA overlap: seg {a[0]} [{a[3]:#x}, {a[3] + a[6]:#x}) vs seg {b[0]} [{b[3]:#x}, ...)"
            )
    file_segs = sorted([s for s in load_segs if s[5] > 0], key=lambda s: s[2])
    for a, b in zip(file_segs, file_segs[1:]):
        if a[2] + a[5] > b[2]:
            raise RuntimeError(
                f"PT_LOAD file overlap: seg {a[0]} [{a[2]:#x}, {a[2] + a[5]:#x}) vs seg {b[0]} [{b[2]:#x}, ...)"
            )

    last_end = by_pa[-1][4] + by_pa[-1][6]
    if last_end > FB_BASE:
        raise RuntimeError(f"PT_LOAD end {last_end:#x} overlaps FB_BASE {FB_BASE:#x}")
    if FB_BASE + FB_SIZE > RAM_END:
        raise RuntimeError(
            f"framebuffer [{FB_BASE:#x}, {FB_BASE + FB_SIZE:#x}) overflows RAM end {RAM_END:#x}"
        )

    return [(s[0], s[1], s[4], s[5], s[6]) for s in load_segs]


def build_probe(work_dir):
    obj = os.path.join(work_dir, "probe.o")
    elf = os.path.join(work_dir, "probe.elf")
    subprocess.run(
        [
            CLANG,
            "--target=aarch64-unknown-none-elf",
            "-march=armv9.2-a+sve2+memtag+pauth",
            "-ffreestanding",
            "-nostdlib",
            "-c",
            PROBE_S,
            "-o",
            obj,
        ],
        check=True,
    )
    subprocess.run(
        [LD_LLD, "-T", LINK_LD, "-nostdlib", obj, "-o", elf],
        check=True,
    )
    segs = verify_elf_wx(elf)
    return elf, segs


def run_qemu_mode(elf_path, ufs_img, virt_on):
    mode = "EL2" if virt_on else "EL1"
    virt_flag = "on" if virt_on else "off"
    cmd = [
        QEMU,
        "-machine",
        f"virt,gic-version=3,mte=on,iommu=smmuv3,virtualization={virt_flag}",
        "-cpu",
        "max",
        "-smp",
        "2",
        "-m",
        "256M",
        "-nographic",
        "-no-reboot",
        "-kernel",
        elf_path,
        "-device",
        "ramfb",
        "-drive",
        f"file={ufs_img},if=none,format=raw,id=ufsdrv0",
        "-device",
        "ufs,id=ufs0",
        "-device",
        "ufs-lu,drive=ufsdrv0,lun=0",
        "-device",
        "sdhci-pci",
        "-device",
        "qemu-xhci",
        "-device",
        "virtio-tablet-pci,iommu_platform=on,disable-legacy=on",
        "-device",
        "virtio-net-pci,iommu_platform=on,disable-legacy=on,netdev=n0",
        "-netdev",
        "user,id=n0",
    ]
    proc = subprocess.run(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=30,
        text=True,
        errors="replace",
    )
    stdout = proc.stdout
    stderr = proc.stderr
    combined = stdout + "\n" + stderr
    missing = [b for b in EXPECTED_BEACONS if f"[BRACE-VPHONE] {b}" not in stdout]
    forbidden = [m for m in FORBIDDEN_MARKERS if m in combined]
    if proc.returncode != 0 or missing or forbidden:
        raise RuntimeError(
            f"QEMU {mode} failed rc={proc.returncode} missing={missing} forbidden={forbidden}\n"
            f"STDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        )
    return mode, stdout


def verify_bootimg_roundtrip(elf_path, work_dir):
    rc = make_bootimg.run_selftest()
    if rc != 0:
        raise RuntimeError("make_bootimg selftest failed")
    with open(elf_path, "rb") as f:
        kernel = f.read()
    ramdisk = b"BRACE_RAMDISK_PAYLOAD" * 32
    second = b"BRACE_SECOND_PAYLOAD" * 16
    recovery_dtbo = b"BRACE_DTBO_PAYLOAD" * 24
    dtb = b"\xd0\x0d\xfe\xed" + struct.pack(">I", 64) + b"milos-fp6-synthetic-dtb".ljust(56, b"\x00")
    sig = b"BRACESIG" * 16
    v2_path = os.path.join(work_dir, "vphone_v2.img")
    v4_path = os.path.join(work_dir, "vphone_v4.img")
    v2_bytes = make_bootimg.pack_v2(
        kernel=kernel,
        dtb=dtb,
        ramdisk=ramdisk,
        second=second,
        recovery_dtbo=recovery_dtbo,
        cmdline="console=ttyAMA0",
        extra_cmdline="androidboot.slot_suffix=_a",
    )
    v4_bytes = make_bootimg.pack_v4(
        kernel=kernel,
        ramdisk=ramdisk,
        signature=sig,
        cmdline="console=ttyAMA0",
    )
    with open(v2_path, "wb") as f:
        f.write(v2_bytes)
    with open(v4_path, "wb") as f:
        f.write(v4_bytes)
    u2 = make_bootimg.unpack_bootimg(v2_bytes)
    u4 = make_bootimg.unpack_bootimg(v4_bytes)
    if (
        u2["header_size"] != 1660
        or u2["kernel"] != kernel
        or u2["ramdisk"] != ramdisk
        or u2["second"] != second
        or u2["recovery_dtbo"] != recovery_dtbo
        or u2["dtb"] != dtb
        or u2["cmdline"] != "console=ttyAMA0"
        or u2["extra_cmdline"] != "androidboot.slot_suffix=_a"
    ):
        raise RuntimeError("v2 roundtrip mismatch")
    if (
        u4["header_size"] != 1584
        or u4["kernel"] != kernel
        or u4["ramdisk"] != ramdisk
        or u4["signature"] != sig
        or u4["cmdline"] != "console=ttyAMA0"
    ):
        raise RuntimeError("v4 roundtrip mismatch")

    make_bootimg.run_negative_tests()
    return len(v2_bytes), len(v4_bytes)


def main():
    work_dir = tempfile.mkdtemp(prefix="w9_12_vphone_")
    try:
        elf_path, segs = build_probe(work_dir)
        print("ELF_WX_OK segments=" + ",".join(f"{i}:flags={fl:#x}@pa={pa:#x}" for i, fl, pa, _, _ in segs))
        ufs_img = os.path.join(work_dir, "ufs.raw")
        with open(ufs_img, "wb") as f:
            f.truncate(16 * 1024 * 1024)
        for virt_on in (False, True):
            mode, out = run_qemu_mode(elf_path, ufs_img, virt_on)
            print(f"=== QEMU {mode} ===")
            print(out.strip())
        v2_len, v4_len = verify_bootimg_roundtrip(elf_path, work_dir)
        print(f"BOOTIMG_ROUNDTRIP_OK v2_bytes={v2_len} v4_bytes={v4_len}")
        print("VPHONE_TEST_SUITE_PASSED")
        return 0
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
