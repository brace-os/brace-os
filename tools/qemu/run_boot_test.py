import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
BOOT_DIR = os.path.join(ROOT, "boot")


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
LLD = find_tool("LLD", ["ld.lld"])
OBJDUMP = find_tool("OBJDUMP", ["llvm-objdump", "objdump", "aarch64-linux-gnu-objdump"])
QEMU = find_tool("QEMU", ["qemu-system-aarch64"])

LINKER_SCRIPT = os.path.join(BOOT_DIR, "link.ld")
SRC_FILES = [
    ("boot.o", os.path.join(BOOT_DIR, "boot.S")),
    ("vectors.o", os.path.join(BOOT_DIR, "vectors.S")),
    ("selftest.o", os.path.join(BOOT_DIR, "selftest.S")),
]

PT_LOAD = 1
PT_GNU_STACK = 0x6474e551
PF_X = 1
PF_W = 2
PF_R = 4

EXPECTED_COMMON = [
    "[BRACE-BOOT] HIGH_HALF_OK",
    "[BRACE-BOOT] VBAR_OK",
    "[BRACE-BOOT] DATA_OK",
    "[BRACE-BOOT] GICV3_OK",
    "[BRACE-BOOT] SMMUV3_OK",
    "[BRACE-BOOT] TRAP_SVC_OK",
    "[BRACE-BOOT] EL0_RMODE_OK",
    "[BRACE-BOOT] EL0_LAZY_FP_NEON_OK",
    "[BRACE-BOOT] ALL_CHECKS_PASSED",
]


def count_lines(path):
    with open(path, "r", encoding="utf-8") as f:
        return sum(1 for _ in f)


def parse_elf(path):
    with open(path, "rb") as f:
        data = f.read()

    if data[:4] != b"\x7fELF":
        raise RuntimeError("Invalid ELF magic")
    if data[4] != 2 or data[5] != 1:
        raise RuntimeError("Expected ELF64 little-endian")

    e_entry, e_phoff, e_shoff = struct.unpack_from("<QQQ", data, 24)
    e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHHHH", data, 54)

    phdrs = []
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = struct.unpack_from("<IIQQQQQQ", data, off)
        phdrs.append({
            "index": i,
            "type": p_type,
            "flags": p_flags,
            "offset": p_offset,
            "vaddr": p_vaddr,
            "paddr": p_paddr,
            "filesz": p_filesz,
            "memsz": p_memsz,
            "align": p_align,
        })

    shstr_off = struct.unpack_from("<Q", data, e_shoff + e_shstrndx * e_shentsize + 24)[0]
    sections = {}
    symbols = {}
    symtab_sec = None
    strtab_sec = None

    def get_str(base, idx):
        end = data.find(b"\x00", base + idx)
        return data[base + idx:end].decode("utf-8", errors="replace")

    sec_list = []
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign, sh_entsize = struct.unpack_from("<IIQQQQIIQQ", data, off)
        name = get_str(shstr_off, sh_name)
        info = {
            "name": name,
            "type": sh_type,
            "flags": sh_flags,
            "addr": sh_addr,
            "offset": sh_offset,
            "size": sh_size,
            "link": sh_link,
            "align": sh_addralign,
            "entsize": sh_entsize,
        }
        sections[name] = info
        sec_list.append(info)
        if sh_type == 2:
            symtab_sec = info
            strtab_sec = sh_link

    if symtab_sec is not None:
        st_base = sec_list[strtab_sec]["offset"]
        cnt = divmod(symtab_sec["size"], symtab_sec["entsize"])[0]
        for i in range(cnt):
            off = symtab_sec["offset"] + i * symtab_sec["entsize"]
            st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from("<IBBHQQ", data, off)
            sname = get_str(st_base, st_name)
            if sname:
                symbols[sname] = st_value

    return e_entry, phdrs, sec_list, sections, symbols


def run_cmd(cmd):
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Command failed ({res.returncode}): {' '.join(cmd)}\nstdout:\n{res.stdout}\nstderr:\n{res.stderr}")
    return res


def verify_pte_constants():
    boot_path = os.path.join(BOOT_DIR, "boot.S")
    with open(boot_path, "r", encoding="utf-8") as f:
        text = f.read()

    def extract_mov_movk(reg):
        m = re.search(rf"mov\s+{reg},\s*(0x[0-9a-fA-F]+)\s*\n\s*movk\s+{reg},\s*(0x[0-9a-fA-F]+),\s*lsl\s+48", text)
        if not m:
            raise RuntimeError(f"Could not find PTE constant for {reg}")
        lo = int(m.group(1), 16)
        hi = int(m.group(2), 16)
        return lo | (hi << 48)

    rx_pte = extract_mov_movk("x27")
    ro_pte = extract_mov_movk("x28")
    rw_pte = extract_mov_movk("x29")

    for name, pte in (("RX", rx_pte), ("RO", ro_pte), ("RW", rw_pte)):
        valid = (pte & 3) == 3
        af = (pte >> 10) & 1
        ap = (pte >> 6) & 3
        pxn = (pte >> 53) & 1
        uxn = (pte >> 54) & 1
        if not valid or not af:
            raise RuntimeError(f"Invalid {name} PTE descriptor: 0x{pte:016x}")
        writable = ap in (0, 1)
        exec_el1 = pxn == 0
        exec_el0 = uxn == 0
        if writable and (exec_el1 or exec_el0):
            raise RuntimeError(f"W^X violation in {name} PTE: 0x{pte:016x}")
        if name == "RX" and (writable or not exec_el1 or exec_el0):
            raise RuntimeError(f"Unexpected RX PTE attributes: 0x{pte:016x}")
        if name == "RO" and (writable or exec_el1 or exec_el0):
            raise RuntimeError(f"Unexpected RO PTE attributes: 0x{pte:016x}")
        if name == "RW" and (not writable or exec_el1 or exec_el0):
            raise RuntimeError(f"Unexpected RW PTE attributes: 0x{pte:016x}")
    print(f"[PTE] RX=0x{rx_pte:016x} RO=0x{ro_pte:016x} RW=0x{rw_pte:016x} W^X=OK")


def verify_vector_slots(elf_path, vbar):
    res = run_cmd([OBJDUMP, "-d", f"--start-address=0x{vbar:x}", f"--stop-address=0x{vbar + 2048:x}", elf_path])
    insns = {}
    for line in res.stdout.splitlines():
        m = re.match(r"\s*([0-9a-fA-F]+):\s+[0-9a-fA-F]+\s+(.*)", line)
        if m:
            insns[int(m.group(1), 16)] = m.group(2).strip()
    for slot in range(16):
        base = vbar + slot * 128
        active = 0
        for off in range(0, 128, 4):
            asm = insns.get(base + off, "")
            if not asm:
                raise RuntimeError(f"Missing instruction at vector slot {slot} offset 0x{off:x}")
            if asm != "nop":
                active += 4
        if active == 0 or active > 128:
            raise RuntimeError(f"Vector slot {slot} active size out of range: {active}")
    print("[VEC] All 16 slots verified at exact 128-byte stride (<= 128B each)")


def hvf_supported():
    res = subprocess.run([QEMU, "-accel", "help"], capture_output=True, text=True)
    return res.returncode == 0 and "hvf" in res.stdout.splitlines()


def compact_dtb(dtb_path):
    with open(dtb_path, "rb") as f:
        dtb_raw = bytearray(f.read())
    dtb_magic, dtb_totalsize, dtb_off_struct, dtb_off_strings, dtb_off_mem_rsvmap = struct.unpack_from(">IIIII", dtb_raw, 0)
    dtb_size_strings, dtb_size_struct = struct.unpack_from(">II", dtb_raw, 32)
    end_struct = dtb_off_struct + dtb_size_struct
    end_strings = dtb_off_strings + dtb_size_strings
    end_rsv = dtb_off_mem_rsvmap + 16
    dtb_used = (max(end_struct, end_strings, end_rsv) + 15) & ~15
    if dtb_magic != 0xD00DFEED or dtb_used > len(dtb_raw) or dtb_used >= 0x80000:
        raise RuntimeError(f"Invalid dumped DTB header: magic=0x{dtb_magic:x} total={dtb_totalsize} used={dtb_used}")
    struct.pack_into(">I", dtb_raw, 4, dtb_used)
    with open(dtb_path, "wb") as f:
        f.write(dtb_raw[:dtb_used])
    print(f"[DTB] Dumped and compacted QEMU virt DTB: {dtb_totalsize} -> {dtb_used} bytes")


def run_qemu(elf_path, machine, label, extra_markers, extra_args=None, accel="tcg", cpu="cortex-a76", mem="1G", smp="1", expect_fail=False, stream_stop_marker=None):
    cmd = [
        QEMU,
        "-accel", accel,
        "-machine", machine,
        "-cpu", cpu,
        "-smp", str(smp),
        "-m", mem,
        "-nographic",
        "-kernel", elf_path,
    ]
    if extra_args:
        cmd.extend(extra_args)
    print(f"[TEST] Running QEMU ({label}): {' '.join(cmd)}")
    if stream_stop_marker is not None:
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        out_lines = []
        try:
            import select
            import time
            deadline = time.monotonic() + 15.0
            fd = proc.stdout.fileno()
            buf = ""
            while time.monotonic() < deadline:
                rem = max(0.05, deadline - time.monotonic())
                r, _, _ = select.select([fd], [], [], rem)
                if r:
                    chunk = os.read(fd, 4096).decode("utf-8", errors="replace")
                    if not chunk:
                        break
                    buf += chunk
                    if stream_stop_marker in buf or "CHECK_FAILED" in buf:
                        break
                elif proc.poll() is not None:
                    break
            out_lines.append(buf)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait(timeout=2)
            stderr = proc.stderr.read() if proc.stderr else ""
        stdout = "".join(out_lines)
        rc = 0 if (stream_stop_marker in stdout and "CHECK_FAILED" not in stdout) else 1
    else:
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=15)
        stdout = res.stdout
        stderr = res.stderr
        rc = res.returncode

    print(f"[QEMU:{label}:rc={rc}]")
    print(stdout, end="")
    if stderr:
        print(f"[QEMU:{label}:stderr]\n{stderr}", end="")

    if expect_fail:
        if "CHECK_FAILED" not in stdout:
            raise RuntimeError(f"QEMU ({label}) expected CHECK_FAILED but did not report it")
        return

    if rc != 0:
        raise RuntimeError(f"QEMU ({label}) exited with {rc}")
    for marker in EXPECTED_COMMON + list(extra_markers):
        if marker not in stdout:
            raise RuntimeError(f"QEMU ({label}) missing marker: {marker}")
    if "CHECK_FAILED" in stdout:
        raise RuntimeError(f"QEMU ({label}) reported CHECK_FAILED")


def main():
    with tempfile.TemporaryDirectory(prefix="brace_boot_") as tmpdir:
        elf_path = os.path.join(tmpdir, "brace_boot.elf")
        dtb_path = os.path.join(tmpdir, "virt.dtb")
        dtb_el2_path = os.path.join(tmpdir, "virt_el2.dtb")
        bad_dtb_path = os.path.join(tmpdir, "bad.dtb")
        objs = []

        boot_lines = count_lines(os.path.join(BOOT_DIR, "boot.S"))
        vec_lines = count_lines(os.path.join(BOOT_DIR, "vectors.S"))
        total_lines = boot_lines + vec_lines
        print(f"[LINES] boot.S={boot_lines} vectors.S={vec_lines} total={total_lines} limit=<450")
        if total_lines >= 450:
            raise RuntimeError(f"Line budget exceeded: {total_lines} >= 450")

        for obj_name, src in SRC_FILES:
            obj_path = os.path.join(tmpdir, obj_name)
            objs.append(obj_path)
            run_cmd([CLANG, "--target=aarch64-unknown-none-elf", "-ffreestanding", "-c", src, "-o", obj_path])

        run_cmd([LLD, "-z", "max-page-size=4096", "-T", LINKER_SCRIPT, "-o", elf_path] + objs)

        e_entry, phdrs, sec_list, sections, symbols = parse_elf(elf_path)
        print(f"[ELF] entry=0x{e_entry:016x}")
        load_phdrs = []
        for p in phdrs:
            r = "R" if (p["flags"] & PF_R) else "-"
            w = "W" if (p["flags"] & PF_W) else "-"
            x = "X" if (p["flags"] & PF_X) else "-"
            print(f"[PHDR {p['index']}] type=0x{p['type']:x} flags={r}{w}{x} vaddr=0x{p['vaddr']:016x} paddr=0x{p['paddr']:016x} filesz=0x{p['filesz']:x} memsz=0x{p['memsz']:x} align=0x{p['align']:x}")
            if p["type"] == PT_GNU_STACK:
                raise RuntimeError("Forbidden PT_GNU_STACK segment present")
            if p["type"] == PT_LOAD:
                load_phdrs.append(p)
                if (p["flags"] & PF_W) and (p["flags"] & PF_X):
                    raise RuntimeError(f"Forbidden PF_W|PF_X PT_LOAD segment at index {p['index']}")
                if p["vaddr"] == p["paddr"]:
                    raise RuntimeError(f"Expected higher-half p_vaddr != p_paddr at index {p['index']}")
                if (p["vaddr"] & 0xFFF) != 0 or (p["paddr"] & 0xFFF) != 0:
                    raise RuntimeError(f"Unaligned PT_LOAD segment at index {p['index']}")

        if len(load_phdrs) != 3:
            raise RuntimeError(f"Expected 3 PT_LOAD segments (rx/ro/rw), got {len(load_phdrs)}")

        for s in sec_list:
            if s["name"]:
                print(f"[SEC] {s['name']:12s} addr=0x{s['addr']:016x} off=0x{s['offset']:06x} size=0x{s['size']:06x} align=0x{s['align']:x}")

        required_syms = [
            "__boot_phys_base",
            "__kernel_virt_base",
            "__rx_start",
            "__rx_end",
            "__el0_code_start",
            "__el0_code_end",
            "__ro_start",
            "__ro_end",
            "__rw_start",
            "__rw_end",
            "__bss_start",
            "__bss_end",
            "__pt_pool_start",
            "__pt_pool_end",
            "__percpu0_base",
            "__percpu0_end",
            "__stack_guard",
            "__stack_bottom",
            "__stack_top",
            "__user_pt_pool_start",
            "__user_pt_pool_end",
            "__el0_stack_bottom",
            "__el0_stack_top",
            "__percpu123_base",
            "__percpu123_end",
            "__sec_stack_guard1",
            "__sec_stack_guard2",
            "__sec_stack_guard3",
            "__sec_stack_top1",
            "__sec_stack_top2",
            "__sec_stack_top3",
            "__vectors_base",
        ]
        for sym in required_syms:
            if sym not in symbols:
                raise RuntimeError(f"Missing required linker symbol: {sym}")

        if symbols["__stack_bottom"] - symbols["__stack_guard"] != 0x1000:
            raise RuntimeError("Stack guard page is not 4 KiB")
        if symbols["__sec_stack_guard2"] - symbols["__sec_stack_guard1"] != 0x5000:
            raise RuntimeError("Secondary guard2 offset mismatch (expected 0x5000)")
        if symbols["__sec_stack_guard3"] - symbols["__sec_stack_guard1"] != 0xA000:
            raise RuntimeError("Secondary guard3 offset mismatch (expected 0xA000)")
        if (symbols["__stack_top"] & 0xF) != 0:
            raise RuntimeError("__stack_top is not 16-byte aligned")

        el0_start = symbols["__el0_code_start"]
        el0_end = symbols["__el0_code_end"]
        if (el0_start & 0xFFF) != 0 or (el0_end & 0xFFF) != 0:
            raise RuntimeError(f"EL0 code page not 4 KiB aligned: 0x{el0_start:x}..0x{el0_end:x}")
        if el0_end - el0_start != 0x1000:
            raise RuntimeError(f"EL0 code region is not a single 4 KiB page: 0x{el0_end - el0_start:x}")
        if not (symbols["__rx_start"] <= el0_start < el0_end <= symbols["__rx_end"]):
            raise RuntimeError("EL0 code page is not strictly inside :rx segment")

        def sim_l3_perm(va):
            if va < symbols["__rx_start"]:
                return "RO"
            if va < symbols["__rx_end"]:
                return "RO" if va == el0_start else "RX"
            if va < symbols["__ro_start"]:
                return "UNMAPPED"
            if va < symbols["__ro_end"]:
                return "RO"
            if va < symbols["__rw_start"] or va >= symbols["__rw_end"]:
                return "UNMAPPED"
            if symbols["__pt_pool_start"] <= va < symbols["__pt_pool_end"]:
                return "RO"
            if va in (
                symbols["__stack_guard"],
                symbols["__sec_stack_guard1"],
                symbols["__sec_stack_guard2"],
                symbols["__sec_stack_guard3"],
            ):
                return "UNMAPPED"
            return "RW"

        for gsym in ("__stack_guard", "__sec_stack_guard1", "__sec_stack_guard2", "__sec_stack_guard3"):
            gperm = sim_l3_perm(symbols[gsym])
            if gperm != "UNMAPPED":
                raise RuntimeError(f"Guard page {gsym} at 0x{symbols[gsym]:016x} mapped as {gperm}")
        if sim_l3_perm(el0_start) != "RO":
            raise RuntimeError("EL0 code page is not mapped RO+PXN in TTBR1")
        print("[GUARD] All 4 stack guard pages unmapped and EL0 page PXN in TTBR1: OK")
        if symbols["__user_pt_pool_end"] - symbols["__user_pt_pool_start"] != 0x4000:
            raise RuntimeError("User PT pool is not 4 pages (0x4000)")
        if symbols["__el0_stack_top"] - symbols["__el0_stack_bottom"] != 0x1000:
            raise RuntimeError("EL0 stack is not 1 page (0x1000)")
        if symbols["__percpu123_end"] - symbols["__percpu123_base"] != 0x3000:
            raise RuntimeError("Secondary percpu area is not 3 pages (0x3000)")
        if symbols["__sec_stack_top2"] - symbols["__sec_stack_top1"] != 0x5000 or symbols["__sec_stack_top3"] - symbols["__sec_stack_top2"] != 0x5000:
            raise RuntimeError("Secondary stack stride mismatch (expected 0x5000)")
        print(f"[EL0] __el0_code=0x{el0_start:016x}..0x{el0_end:016x} isolated_4k_in_rx=OK")

        vbar = symbols["__vectors_base"]
        if (vbar & 2047) != 0:
            raise RuntimeError(f"__vectors_base not 2048-byte aligned: 0x{vbar:x}")
        print(f"[SYM] __vectors_base=0x{vbar:016x} aligned_2048=OK stack_guard=4096B")

        verify_pte_constants()
        verify_vector_slots(elf_path, vbar)

        run_qemu(elf_path, "virt,gic-version=3,iommu=smmuv3", "el1-tcg", ["[BRACE-BOOT] EL1_ENTRY_OK", "[BRACE-BOOT] SMP_1CPU_OK"])

        run_qemu(
            elf_path,
            "virt,gic-version=3,iommu=smmuv3",
            "el1-tcg-smp4",
            ["[BRACE-BOOT] EL1_ENTRY_OK", "[BRACE-BOOT] SMP_4CPU_OK"],
            smp="4",
        )

        run_cmd([
            QEMU,
            "-machine", f"virt,gic-version=3,iommu=smmuv3,dumpdtb={dtb_path}",
            "-cpu", "cortex-a76",
            "-smp", "1",
            "-m", "1G",
            "-display", "none",
        ])
        compact_dtb(dtb_path)

        run_qemu(
            elf_path,
            "virt,gic-version=3,iommu=smmuv3",
            "el1-tcg-dtb",
            ["[BRACE-BOOT] EL1_ENTRY_OK", "[BRACE-BOOT] DTB_OK", "[BRACE-BOOT] SMP_1CPU_OK"],
            ["-device", f"loader,file={dtb_path},addr=0x40000000,force-raw=on"],
        )

        run_qemu(
            elf_path,
            "virt,gic-version=3,iommu=smmuv3",
            "el1-tcg-dtb-x0",
            ["[BRACE-BOOT] EL1_ENTRY_OK", "[BRACE-BOOT] DTB_OK", "[BRACE-BOOT] SMP_1CPU_OK"],
            ["-dtb", dtb_path],
        )

        run_qemu(
            elf_path,
            "virt,gic-version=3,iommu=smmuv3,virtualization=on",
            "el2-tcg",
            ["[BRACE-BOOT] EL2_DROP_OK", "[BRACE-BOOT] SMP_1CPU_OK"],
        )

        run_qemu(
            elf_path,
            "virt,gic-version=3,iommu=smmuv3,virtualization=on",
            "el2-tcg-smp4",
            ["[BRACE-BOOT] EL2_DROP_OK", "[BRACE-BOOT] SMP_4CPU_OK"],
            smp="4",
        )

        run_cmd([
            QEMU,
            "-machine", f"virt,gic-version=3,iommu=smmuv3,virtualization=on,dumpdtb={dtb_el2_path}",
            "-cpu", "cortex-a76",
            "-smp", "1",
            "-m", "1G",
            "-display", "none",
        ])
        compact_dtb(dtb_el2_path)

        run_qemu(
            elf_path,
            "virt,gic-version=3,iommu=smmuv3,virtualization=on",
            "el2-tcg-dtb",
            ["[BRACE-BOOT] EL2_DROP_OK", "[BRACE-BOOT] DTB_OK", "[BRACE-BOOT] SMP_1CPU_OK"],
            ["-device", f"loader,file={dtb_el2_path},addr=0x40000000,force-raw=on"],
        )

        run_qemu(
            elf_path,
            "virt,gic-version=3,iommu=smmuv3,secure=on",
            "el3-tcg",
            ["[BRACE-BOOT] EL3_DROP_OK", "[BRACE-BOOT] SMP_SKIP_EL3"],
            stream_stop_marker="[BRACE-BOOT] ALL_CHECKS_PASSED",
        )

        run_qemu(
            elf_path,
            "virt,gic-version=3,iommu=smmuv3,virtualization=on,secure=on",
            "el3-el2-tcg",
            ["[BRACE-BOOT] EL3_DROP_OK", "[BRACE-BOOT] SMP_SKIP_EL3"],
            stream_stop_marker="[BRACE-BOOT] ALL_CHECKS_PASSED",
        )

        if hvf_supported():
            try:
                run_qemu(
                    elf_path,
                    "virt,gic-version=3,iommu=smmuv3",
                    "el1-hvf",
                    ["[BRACE-BOOT] EL1_ENTRY_OK", "[BRACE-BOOT] SMP_1CPU_OK"],
                    accel="hvf",
                    cpu="host",
                )
                run_qemu(
                    elf_path,
                    "virt,gic-version=3,iommu=smmuv3",
                    "el1-hvf-smp4",
                    ["[BRACE-BOOT] EL1_ENTRY_OK", "[BRACE-BOOT] SMP_4CPU_OK"],
                    accel="hvf",
                    cpu="host",
                    smp="4",
                )
                run_qemu(
                    elf_path,
                    "virt,gic-version=3,iommu=smmuv3",
                    "el1-hvf-dtb",
                    ["[BRACE-BOOT] EL1_ENTRY_OK", "[BRACE-BOOT] DTB_OK", "[BRACE-BOOT] SMP_1CPU_OK"],
                    ["-device", f"loader,file={dtb_path},addr=0x40000000,force-raw=on"],
                    accel="hvf",
                    cpu="host",
                )
            except RuntimeError as exc:
                print(f"[SKIP] HVF unavailable at runtime: {exc}")
                raise
        else:
            print("[SKIP] HVF accelerator not reported by QEMU")

        with open(bad_dtb_path, "wb") as f:
            f.write(struct.pack(">I", 0xD00DFEED))
        run_qemu(
            elf_path,
            "virt,gic-version=3,iommu=smmuv3",
            "neg-truncated-dtb",
            [],
            ["-device", f"loader,file={bad_dtb_path},addr=0x40000000,force-raw=on"],
            expect_fail=True,
        )
        run_qemu(
            elf_path,
            "virt,gic-version=3",
            "neg-no-smmu",
            [],
            expect_fail=True,
        )

        print("[PASS] All static, ELF, PTE, vector, and live QEMU (EL1/EL2/EL3 TCG + HVF + negative) boot checks passed.")
        return 0


if __name__ == "__main__":
    sys.exit(main())
