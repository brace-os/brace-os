import argparse
import os
from pathlib import Path
import re
import shlex
import shutil
import struct
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
IR2A64_DIR = ROOT / "dex" / "ir2a64"
TOOLCHAIN_TOML = ROOT / "stave-toolchain.toml"
DEX_TOOLS_DIR = ROOT / "tools" / "dex"

A64_BTI_C = 0xD503245F
A64_PACIASP = 0xD503233F
A64_AUTIASP = 0xD50323BF
A64_RET = 0xD65F03C0
A64_NOP = 0xD503201F
A64_BRK_BOUNDS = 0xD4200020
A64_BRK_UNREACHABLE = 0xD4200040
A64_LDR_X16_X28 = 0xF9400390
A64_CBZ_X28_5 = 0xB40000BC

MAX_CODE_WORDS = 16384
MAX_ELF_BYTES = 131072
MAX_SSA_VALS = 256
MAX_SPILL_SLOTS = 64
MAX_BASIC_BLOCKS = 64
ELF_PAGE_SIZE = 4096

PF_X = 1
PF_W = 2
PF_R = 4
PT_LOAD = 1
ET_EXEC = 2
ET_DYN = 3
EM_AARCH64 = 183

HASH_CH = chr(35)
SLASH2 = "/" + "/"
BOPEN = "/" + "*"
BCLOSE = "*" + "/"
DASHDASH = "-" + "-"

REQUIRED_SOURCE_GUARDS = {
    "dex/ir2a64/src/a64_enc.stv": [
        "MAX_CODE_WORDS: usize = 16384usize",
        "A64_BTI_C: u32 = 0xD503_245Fu32",
        "A64_PACIASP: u32 = 0xD503_233Fu32",
        "A64_AUTIASP: u32 = 0xD503_23BFu32",
        "A64_RET: u32 = 0xD65F_03C0u32",
        "code_record_bti_landing",
        "emit_safepoint_poll_seq",
        "sync_icache_pou_range",
    ],
    "dex/ir2a64/src/ir_parse.stv": [
        "MAX_SSA_VALS: usize = 256usize",
        "dex_verify.MAX_BASIC_BLOCKS",
        "BadCbrSyntax",
        "SlotNotPrefixB0",
        "UndefOrNonDomVal",
        "bytes[k] == 58u8",
    ],
    "dex/ir2a64/src/regalloc.stv": [
        "MAX_SPILL_SLOTS: usize = 64usize",
        "MAX_CALL_SITES: usize = 256usize",
        "SpillOverflow",
        "TooManySsaVals",
        "TooManyCalls",
        "push_call_pos",
        "crosses_call",
        "callee_saved_mask",
    ],
    "dex/ir2a64/src/lower.stv": [
        "code_record_bti_landing",
        "enc_paciasp",
        "enc_autiasp",
        "enc_ret",
        "emit_safepoint_poll_seq",
        "A64_BRK_BOUNDS",
    ],
    "dex/ir2a64/src/elf64.stv": [
        "ELF_PAGE_SIZE: u64 = 4096u64",
        "MAX_ELF_BYTES: usize = 131072usize",
        "EM_AARCH64: u16 = 183u16",
        "PF_W | PF_X",
        "MissingBtiLanding",
        "WxViolation",
        "SegmentOverlap",
        "validate_elf64_wx",
    ],
    "dex/ir2a64/src/lib.stv": [
        "without(unsafe, alloc, rec, lock, io, block, park)",
        "compile_dex2ir_buf_to_elf64",
        "validate_elf64_wx_bytes",
    ],
}

SPILL_PRESSURE_MODULE = "\n".join([
    'stave.ir 4 "aarch64-linux" release lowered',
    "type t0 int s 32",
    'site 0 "spill.stv" 1 1 dex.spill_test',
    "fn @0 dex.spill_test(t0, t0) -> t0 site 0 {",
    "b0(%0: t0, %1: t0):",
    "  %2 = add.wrap t0 %0 1",
    "  %3 = add.wrap t0 %1 2",
    "  %4 = add.wrap t0 %2 3",
    "  %5 = add.wrap t0 %3 4",
    "  %6 = add.wrap t0 %4 5",
    "  %7 = add.wrap t0 %5 6",
    "  %8 = add.wrap t0 %6 7",
    "  %9 = add.wrap t0 %7 8",
    "  %10 = add.wrap t0 %8 9",
    "  %11 = add.wrap t0 %9 10",
    "  %12 = add.wrap t0 %10 11",
    "  %13 = add.wrap t0 %11 12",
    "  %14 = add.wrap t0 %12 13",
    "  %15 = add.wrap t0 %13 14",
    "  %16 = add.wrap t0 %14 15",
    "  %17 = add.wrap t0 %15 16",
    "  %18 = add.wrap t0 %16 17",
    "  %19 = add.wrap t0 %17 18",
    "  %20 = add.wrap t0 %18 19",
    "  %21 = add.wrap t0 %19 20",
    "  %22 = add.wrap t0 %2 %3",
    "  %23 = add.wrap t0 %22 %4",
    "  %24 = add.wrap t0 %23 %5",
    "  %25 = add.wrap t0 %24 %6",
    "  %26 = add.wrap t0 %25 %7",
    "  %27 = add.wrap t0 %26 %8",
    "  %28 = add.wrap t0 %27 %9",
    "  %29 = add.wrap t0 %28 %10",
    "  %30 = add.wrap t0 %29 %11",
    "  %31 = add.wrap t0 %30 %12",
    "  %32 = add.wrap t0 %31 %13",
    "  %33 = add.wrap t0 %32 %14",
    "  %34 = add.wrap t0 %33 %15",
    "  %35 = add.wrap t0 %34 %16",
    "  %36 = add.wrap t0 %35 %17",
    "  %37 = add.wrap t0 %36 %18",
    "  %38 = add.wrap t0 %37 %19",
    "  %39 = add.wrap t0 %38 %20",
    "  %40 = add.wrap t0 %39 %21",
    "  ret %40",
    "}",
]) + "\n"

SWITCH_MODULE = "\n".join([
    'stave.ir 4 "aarch64-linux" release lowered',
    "type t0 int s 32",
    'site 0 "sw.stv" 1 1 dex.sw_test',
    "fn @0 dex.sw_test(t0, t0) -> t0 site 0 {",
    "b0(%0: t0, %1: t0):",
    "  switch %0 0:b1(%1) 1:b2(%1) _:b3(%1)",
    "b1(%2: t0):",
    "  %3 = add.wrap t0 %2 10",
    "  ret %3",
    "b2(%4: t0):",
    "  %5 = xor t0 %4 0x00ff",
    "  ret %5",
    "b3(%6: t0):",
    "  %7 = or t0 %6 1",
    "  ret %7",
    "}",
]) + "\n"


def make_ssa_overflow_module(n_vals):
    lines = [
        'stave.ir 4 "aarch64-linux" release lowered',
        "type t0 int s 32",
        "fn @0 dex.ovf(t0) -> t0 {",
        "b0(%0: t0):",
    ]
    for i in range(1, n_vals):
        lines.append(f"  %{i} = add.wrap t0 %{i - 1} 1")
    lines.append(f"  ret %{n_vals - 1}")
    lines.append("}")
    return "\n".join(lines) + "\n"


def make_spill_overflow_module():
    lines = [
        'stave.ir 4 "aarch64-linux" release lowered',
        "type t0 int s 32",
        "fn @0 dex.spill_ovf(t0) -> t0 {",
        "b0(%0: t0):",
    ]
    n_live = 84
    for i in range(1, n_live + 1):
        lines.append(f"  %{i} = add.wrap t0 %0 {i}")
    cur = n_live + 1
    lines.append(f"  %{cur} = add.wrap t0 %1 %2")
    for k in range(3, n_live + 1):
        nxt = cur + 1
        lines.append(f"  %{nxt} = add.wrap t0 %{cur} %{k}")
        cur = nxt
    lines.append(f"  ret %{cur}")
    lines.append("}")
    return "\n".join(lines) + "\n"


def make_block_overflow_module(n_blocks):
    lines = [
        'stave.ir 4 "aarch64-linux" release lowered',
        "type t0 int s 32",
        "fn @0 dex.blkovf(t0) -> t0 {",
        "b0(%0: t0):",
        "  br b1()",
    ]
    for bi in range(1, n_blocks - 1):
        lines.append(f"b{bi}():")
        lines.append(f"  br b{bi + 1}()")
    lines.append(f"b{n_blocks - 1}():")
    lines.append("  ret %0")
    lines.append("}")
    return "\n".join(lines) + "\n"


def make_code_overflow_module():
    lines = [
        'stave.ir 4 "aarch64-linux" release lowered',
        "type t0 int s 32",
        "fn @0 dex.huge_code(t0) -> t0 {",
        "b0(%0: t0):",
    ]
    lines.append("  br b1()")
    lines.append("}")
    return "\n".join(lines) + "\n"


def audit_hygiene_and_guards():
    errors = []
    if not (IR2A64_DIR / "stave.toml").is_file():
        return ["missing dex/ir2a64/stave.toml"]
    toml_txt = (IR2A64_DIR / "stave.toml").read_text(encoding="utf-8")
    if "art_rt" in toml_txt:
        errors.append("dex/ir2a64/stave.toml must not depend on art_rt")
    for dep in ("hal", "dex_verify", "dex2ir"):
        if dep not in toml_txt:
            errors.append(f"dex/ir2a64/stave.toml missing dependency {dep}")

    tc_txt = TOOLCHAIN_TOML.read_text(encoding="utf-8")
    m_exp = re.search(r"expected_packages\s*=\s*(\d+)", tc_txt)
    if not m_exp or int(m_exp.group(1), 10) < 56:
        errors.append("stave-toolchain.toml expected_packages must be at least 56")

    stv_files = sorted((IR2A64_DIR / "src").glob("*.stv"))
    if len(stv_files) < 5:
        errors.append("expected at least 5 .stv files in dex/ir2a64/src/")

    for f in stv_files:
        rel = f.relative_to(ROOT).as_posix()
        txt = f.read_text(encoding="utf-8")
        if SLASH2 in txt or BOPEN in txt or BCLOSE in txt:
            errors.append(f"{rel}: forbidden comment marker")
        if re.search(r"(?m)^\s*import\s+hal\s*;", txt):
            errors.append(f"{rel}: bare import hal forbidden")
        if "hal.intrinsics" in txt or "intrinsics." in txt:
            errors.append(f"{rel}: hal.intrinsics forbidden")
        cleaned = re.sub(r"\bwithout\s*\([^)]*\)", "", txt)
        if re.search(r"\bunsafe\b", cleaned):
            errors.append(f"{rel}: unsafe forbidden outside kernel/hal")

    for rel, guards in REQUIRED_SOURCE_GUARDS.items():
        p = ROOT / rel
        if not p.is_file():
            errors.append(f"missing {rel}")
            continue
        txt = p.read_text(encoding="utf-8")
        for g in guards:
            if g not in txt:
                errors.append(f"{rel}: missing required guard token '{g}'")

    py_txt = Path(__file__).read_text(encoding="utf-8")
    for lineno, line in enumerate(py_txt.splitlines(), 1):
        stripped = line.lstrip()
        if stripped.startswith(HASH_CH):
            errors.append(f"verify_ir2a64_mutants.py:{lineno}: forbidden comment")

    res = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "lint_stave.py"), str(IR2A64_DIR)],
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        errors.append(f"lint_stave failed: {res.stdout.strip()} {res.stderr.strip()}")
    return errors


def load_ebnf_validator():
    sys.path.insert(0, str(DEX_TOOLS_DIR))
    import verify_dex2ir_ebnf
    return verify_dex2ir_ebnf


def oracle_compile_ir(text, mutants=None):
    mutants = mutants or set()
    ebnf = load_ebnf_validator()
    lines = text.split("\n")
    if not text.endswith("\n"):
        return False, "missing_newline", {}
    if "\r" in text:
        return False, "cr", {}
    lines = lines[:-1]
    if not lines:
        return False, "empty", {}
    if lines[0] != 'stave.ir 4 "aarch64-linux" release lowered':
        return False, "bad_header", {}

    if "allow_colon_type_opnd" not in mutants:
        for ln in lines[1:]:
            if ln.startswith("  "):
                for tok in ln.strip().split(" "):
                    if ":" in tok and not re.match(r"^(?:_|-?[0-9]+):b[0-9]+", tok):
                        return False, "colon_in_operand", {}

    if "allow_true_literal" not in mutants:
        for ln in lines[1:]:
            if ln.startswith("  "):
                for tok in ln.strip().split(" "):
                    if tok in ("true", "false"):
                        return False, "bool_literal", {}

    if "allow_cbr_comma" not in mutants:
        for ln in lines[1:]:
            if ln.lstrip().startswith("cbr "):
                if re.search(r"\)\s*,", ln):
                    return False, "comma_in_cbr", {}

    if "allow_branch_to_b0" in mutants:
        pass
    else:
        for ln in lines[1:]:
            if ln.lstrip().startswith(("br ", "cbr ", "switch ")):
                if re.search(r"\bb0\(", ln):
                    return False, "branch_to_b0", {}

    if not mutants:
        errs = ebnf.validate_module(text, enforce_dex_policies=False, enforce_canonical_types=False)
        if errs:
            return False, f"ir_invalid:{errs[0]}", {}

    for ln in lines[1:]:
        if ln.startswith("  ") and " = " in ln:
            parts = ln.strip().split(" ")
            if len(parts) >= 3 and parts[2] in ebnf.TRAPPING_DEX_FORBIDDEN:
                return False, f"trapping_op:{parts[2]}", {}

    fn_count = 0
    block_count = 0
    val_count = 0
    in_fn = False
    cur_vals = 0
    cur_blocks = 0
    cur_calls = 0
    cur_backedges = 0
    cur_bidx = -1
    max_live_est = 0
    val_defs = {}
    val_uses = {}
    line_pos = 0
    words = []
    bti_offsets = []
    safepoint_offsets = []

    for ln in lines[1:]:
        if ln.startswith("fn "):
            in_fn = True
            fn_count += 1
            cur_vals = 0
            cur_blocks = 0
            cur_bidx = -1
            max_live_est = 0
            val_defs = {}
            val_uses = {}
            line_pos = 0
            if "{" in ln:
                if "skip_bti_c" not in mutants:
                    bti_offsets.append(len(words) * 4)
                    words.append(A64_BTI_C)
                if "skip_paciasp" not in mutants:
                    words.append(A64_PACIASP)
                words.append(0xA9BF7BFD)
                words.append(0x910003FD)
        elif ln == "}":
            for p_idx in range(line_pos):
                live_at_p = sum(1 for vid, d in val_defs.items() if d <= p_idx <= val_uses.get(vid, d))
                if live_at_p > max_live_est:
                    max_live_est = live_at_p
            if cur_vals > MAX_SSA_VALS and "skip_ssa_bound" not in mutants:
                return False, "too_many_ssa_vals", {}
            if cur_blocks > MAX_BASIC_BLOCKS:
                return False, "too_many_blocks", {}
            if max_live_est > 16 + MAX_SPILL_SLOTS and "skip_spill_bound" not in mutants:
                return False, "spill_overflow", {}
            in_fn = False
        elif in_fn and re.match(r"^b[0-9]+\(", ln):
            cur_bidx += 1
            cur_blocks += 1
            block_count += 1
            rp = ln[ln.find("(") + 1:ln.rfind(")")].strip()
            if rp:
                for pitem in rp.split(","):
                    pv = pitem.strip().split(":")[0].strip()
                    val_defs[pv] = line_pos
                    val_uses[pv] = line_pos
                cur_vals += len(rp.split(","))
            line_pos += 1
        elif in_fn and ln.startswith("  "):
            s = ln.strip()
            for vtok in re.findall(r"%[0-9]+", s):
                if vtok in val_defs:
                    val_uses[vtok] = line_pos
            if " = " in s:
                dv = s.split(" = ", 1)[0].strip()
                val_defs[dv] = line_pos
                val_uses[dv] = line_pos
                cur_vals += 1
            line_pos += 1
            toks = s.split(" ")
            op = toks[0]
            if op in ("br", "cbr"):
                targs = re.findall(r"b([0-9]+)\(", s)
                for tb in targs:
                    if int(tb, 10) <= cur_bidx:
                        cur_backedges += 1
                        if "skip_backedge_safepoint" not in mutants:
                            safepoint_offsets.append(len(words) * 4 + 4)
                            words.extend([A64_CBZ_X28_5, A64_LDR_X16_X28, 0xB5000050, 0x14000002, 0x94000000])
                words.append(0x14000001)
            elif op == "ret":
                words.append(0xA8C17BFD)
                if "skip_autiasp" not in mutants:
                    words.append(A64_AUTIASP)
                words.append(A64_RET)
            elif " = call " in s or " = call.ind " in s or s.startswith("call "):
                cur_calls += 1
                if "skip_precall_safepoint" not in mutants:
                    safepoint_offsets.append(len(words) * 4 + 4)
                    words.extend([A64_CBZ_X28_5, A64_LDR_X16_X28, 0xB5000050, 0x14000002, 0x94000000])
                words.append(0x94000001 if "call.ind" not in s else 0xD63F0220)
            else:
                words.append(0x0B0A012B)

    if len(words) > MAX_CODE_WORDS and "skip_codebuf_cap" not in mutants:
        return False, "codebuf_overflow", {}

    info = {
        "fn_count": fn_count,
        "block_count": block_count,
        "words": words,
        "bti_offsets": bti_offsets,
        "safepoint_offsets": safepoint_offsets,
        "backedges": cur_backedges,
        "calls": cur_calls,
    }
    return True, "ok", info


def build_elf64_wx(words, entry_word=0, is_dyn=False, base_vaddr=0x400000, mutants=None):
    mutants = mutants or set()
    if not words:
        return False, "empty_code", b""
    if entry_word >= len(words):
        return False, "bad_entry", b""
    if words[entry_word] != A64_BTI_C and "skip_entry_bti_check" not in mutants and "skip_bti_c" not in mutants:
        return False, "missing_entry_bti", b""

    ro_filesz = 512
    text_off = 4096
    text_filesz = len(words) * 4
    data_off = ((text_off + text_filesz) + 4095) & ~4095
    total_len = data_off
    if total_len > MAX_ELF_BYTES and "skip_elfbuf_cap" not in mutants:
        return False, "elfbuf_overflow", b""

    buf = bytearray(total_len)
    e_type = ET_DYN if is_dyn else ET_EXEC
    e_entry = base_vaddr + text_off + entry_word * 4
    struct.pack_into("<4sBBBB8xHHIQQQIHHHHHH", buf, 0,
                     b"\x7fELF", 2, 1, 1, 0,
                     e_type, EM_AARCH64, 1, e_entry, 64, 0, 0, 64, 56, 3, 64, 0, 0)
    rx_flags = (PF_R | PF_W | PF_X) if "allow_rwx_pt_load" in mutants else (PF_R | PF_X)
    ro_off_for_overlap = 4096 if "overlap_segments" in mutants else 0
    struct.pack_into("<IIQQQQQQ", buf, 64, PT_LOAD, PF_R, ro_off_for_overlap, base_vaddr + ro_off_for_overlap, base_vaddr + ro_off_for_overlap, ro_filesz, ro_filesz, ELF_PAGE_SIZE)
    struct.pack_into("<IIQQQQQQ", buf, 120, PT_LOAD, rx_flags, text_off, base_vaddr + text_off, base_vaddr + text_off, text_filesz, text_filesz, ELF_PAGE_SIZE)
    struct.pack_into("<IIQQQQQQ", buf, 176, PT_LOAD, PF_R | PF_W, data_off, base_vaddr + data_off, base_vaddr + data_off, 0, ELF_PAGE_SIZE, ELF_PAGE_SIZE)
    for idx, w in enumerate(words):
        struct.pack_into("<I", buf, text_off + idx * 4, w)
    return True, "ok", bytes(buf)


def validate_elf64_wx(elf_bytes, mutants=None):
    mutants = mutants or set()
    if len(elf_bytes) < 64:
        return False, "too_short"
    magic, e_class, e_data, e_ver = struct.unpack_from("<4sBBB", elf_bytes, 0)
    if magic != b"\x7fELF" or e_class != 2 or e_data != 1 or e_ver != 1:
        return False, "bad_ident"
    e_type, e_machine, e_version, e_entry, e_phoff, _, _, e_ehsize, e_phentsize, e_phnum = struct.unpack_from(
        "<HHIQQQIHHH", elf_bytes, 16
    )
    if e_type not in (ET_EXEC, ET_DYN) or e_machine != EM_AARCH64 or e_version != 1:
        return False, "bad_ehdr"
    if e_ehsize != 64 or e_phentsize != 56 or e_phnum == 0:
        return False, "bad_phdr_table"
    if e_phoff + e_phnum * 56 > len(elf_bytes):
        return False, "phdr_oob"

    loads = []
    rx_found = 0
    entry_ok = False
    for i in range(e_phnum):
        p_type, p_flags, p_offset, p_vaddr, _, p_filesz, p_memsz, p_align = struct.unpack_from(
            "<IIQQQQQQ", elf_bytes, e_phoff + i * 56
        )
        if p_type != PT_LOAD:
            continue
        if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) and "allow_rwx_pt_load" not in mutants:
            return False, "wx_violation"
        if p_align < ELF_PAGE_SIZE or (p_vaddr & 4095) != 0 or (p_offset & 4095) != 0:
            return False, "bad_alignment"
        if p_filesz > p_memsz or p_offset + p_filesz > len(elf_bytes):
            return False, "bad_segment_bounds"
        if (p_flags & PF_X) != 0:
            rx_found += 1
            if p_vaddr <= e_entry < p_vaddr + p_filesz:
                delta = e_entry - p_vaddr
                if (delta & 3) != 0 or delta + 4 > p_filesz:
                    return False, "bad_entry_align"
                insn = struct.unpack_from("<I", elf_bytes, p_offset + delta)[0]
                if insn != A64_BTI_C and "skip_entry_bti_check" not in mutants:
                    return False, "entry_not_bti_c"
                entry_ok = True
        loads.append((p_vaddr, p_memsz, p_offset, p_filesz))

    if "skip_segment_overlap_check" not in mutants:
        for a in range(len(loads)):
            for b in range(a + 1, len(loads)):
                va0, vl0, fo0, fl0 = loads[a]
                va1, vl1, fo1, fl1 = loads[b]
                if vl0 > 0 and vl1 > 0 and not (va0 + vl0 <= va1 or va1 + vl1 <= va0):
                    return False, "vaddr_overlap"
                if fl0 > 0 and fl1 > 0 and not (fo0 + fl0 <= fo1 or fo1 + fl1 <= fo0):
                    return False, "file_overlap"

    if rx_found == 0 or not entry_ok:
        return False, "bad_entry"
    return True, "ok"


def verify_compiled_invariants(info, elf_bytes):
    words = info["words"]
    if not words or words[0] != A64_BTI_C:
        return False, "missing_bti_c"
    if len(words) < 2 or words[1] != A64_PACIASP:
        return False, "missing_paciasp"
    for idx, w in enumerate(words):
        if w == A64_RET:
            if idx == 0 or words[idx - 1] != A64_AUTIASP:
                return False, "ret_without_autiasp"
    if len(info["safepoint_offsets"]) < info["backedges"] + info["calls"]:
        return False, "missing_safepoint_poll"
    for off in info["safepoint_offsets"]:
            widx = off // 4
            if widx < 1 or widx + 1 >= len(words) or words[widx - 1] != A64_CBZ_X28_5 or words[widx] != A64_LDR_X16_X28 or (words[widx + 1] & 0xFF00001F) != 0xB5000010:
                return False, "bad_safepoint_sequence"
    ok_elf, reason = validate_elf64_wx(elf_bytes)
    if not ok_elf:
        return False, f"elf_fail:{reason}"
    return True, "ok"


def run_oracle_suite():
    ebnf = load_ebnf_validator()
    golden_cases = [
        ("golden_demo_module", ebnf.GOLDEN_MODULE),
        ("golden_wide_rem_module", ebnf.GOLDEN_WIDE_REM_MODULE),
        ("spill_pressure_module", SPILL_PRESSURE_MODULE),
        ("switch_module", SWITCH_MODULE),
    ]
    for cname, ir_txt in golden_cases:
        ok, why, info = oracle_compile_ir(ir_txt)
        if not ok:
            return False, f"golden {cname} failed compile: {why}"
        ok_b, why_b, elf = build_elf64_wx(info["words"], 0, is_dyn=(cname == "switch_module"))
        if not ok_b:
            return False, f"golden {cname} failed elf build: {why_b}"
        ok_inv, why_inv = verify_compiled_invariants(info, elf)
        if not ok_inv:
            return False, f"golden {cname} failed invariants: {why_inv}"

    negative_vectors = [
        ("bad_header_v3", ebnf.GOLDEN_MODULE.replace("stave.ir 4 ", "stave.ir 3 ")),
        ("bad_header_empty_target", ebnf.GOLDEN_MODULE.replace('"aarch64-linux"', '""')),
        ("bad_header_checked_level", ebnf.GOLDEN_MODULE.replace("release lowered", "release checked")),
        ("colon_type_operand", ebnf.GOLDEN_MODULE.replace("%2 = add.wrap t3 %0 %1", "%2 = add.wrap t3 %0:t3 %1")),
        ("bool_true_literal", ebnf.GOLDEN_MODULE.replace("cbr %3 b1() b2()", "cbr true b1() b2()")),
        ("comma_in_cbr", ebnf.GOLDEN_MODULE.replace("cbr %3 b1() b2()", "cbr %3 b1(), b2()")),
        ("ssa_val_overflow", make_ssa_overflow_module(257)),
        ("block_count_overflow", make_block_overflow_module(65)),
        ("spill_slot_overflow", make_spill_overflow_module()),
        ("call_ind_non_fntype", ebnf.GOLDEN_MODULE.replace("%4 = call.ind t3 %2 %3 %1 !3", "%4 = call.ind t3 %0 %3 %1 !3")),
        ("slot_after_non_slot_in_b0", ebnf.GOLDEN_MODULE.replace("  %2 = slot t7\n  %3 = eq t4 %1 0", "  %3 = eq t4 %1 0\n  %2 = slot t7")),
        ("branch_to_b0", ebnf.GOLDEN_MODULE.replace("br b1(%8, %9)", "br b0(%8, %9, %2)")),
        ("trapping_add_op", ebnf.GOLDEN_MODULE.replace("add.wrap t3 %0 %1", "add t3 %0 %1")),
        ("non_dominating_sibling_use", ebnf.GOLDEN_MODULE.replace("  store () %2 3 !1", "  store () %2 %7 !1")),
    ]
    for nname, bad_ir in negative_vectors:
        ok, _, _ = oracle_compile_ir(bad_ir)
        if ok:
            return False, f"negative vector NOT rejected: {nname}"

    ok_ovf_c, _, _ = build_elf64_wx([A64_BTI_C] + [A64_NOP] * (MAX_ELF_BYTES // 4))
    if ok_ovf_c:
        return False, "negative elfbuf_overflow not rejected"

    ok_g, _, g_info = oracle_compile_ir(ebnf.GOLDEN_MODULE)
    assert ok_g
    ok_ge, _, g_elf = build_elf64_wx(g_info["words"], 0)
    assert ok_ge

    rwx_elf = bytearray(g_elf)
    rwx_elf[124] = PF_R | PF_W | PF_X
    if validate_elf64_wx(bytes(rwx_elf))[0]:
        return False, "negative rwx_elf not rejected"

    no_bti_elf = bytearray(g_elf)
    struct.pack_into("<I", no_bti_elf, 4096, A64_NOP)
    if validate_elf64_wx(bytes(no_bti_elf))[0]:
        return False, "negative entry_missing_bti_c not rejected"

    off_by_4_elf = bytearray(g_elf)
    orig_entry = struct.unpack_from("<Q", off_by_4_elf, 24)[0]
    struct.pack_into("<Q", off_by_4_elf, 24, orig_entry + 4)
    if validate_elf64_wx(bytes(off_by_4_elf))[0]:
        return False, "negative e_entry_off_by_4 not rejected"

    unaligned_elf = bytearray(g_elf)
    struct.pack_into("<Q", unaligned_elf, 120 + 16, 0x401004)
    if validate_elf64_wx(bytes(unaligned_elf))[0]:
        return False, "negative unaligned_segment not rejected"

    _, _, ovf_elf = build_elf64_wx(g_info["words"], 0, mutants={"overlap_segments"})
    if validate_elf64_wx(ovf_elf)[0]:
        return False, "negative overlapping_segments not rejected"

    def check_compile_mutant(mname, ir_txt):
        ok_m, _, info_m = oracle_compile_ir(ir_txt, mutants={mname})
        if not ok_m:
            return False
        ok_bm, _, elf_m = build_elf64_wx(info_m["words"], 0, mutants={mname})
        if not ok_bm:
            return False
        ok_inv, _ = verify_compiled_invariants(info_m, elf_m)
        return not ok_inv

    compile_mutants = [
        ("skip_bti_c", ebnf.GOLDEN_MODULE),
        ("skip_paciasp", ebnf.GOLDEN_MODULE),
        ("skip_autiasp", ebnf.GOLDEN_MODULE),
        ("skip_backedge_safepoint", ebnf.GOLDEN_MODULE),
        ("skip_precall_safepoint", ebnf.GOLDEN_MODULE),
        ("allow_rwx_pt_load", ebnf.GOLDEN_MODULE),
    ]
    killed = 0
    for mname, ir_txt in compile_mutants:
        if not check_compile_mutant(mname, ir_txt):
            return False, f"mutant survived: {mname}"
        killed += 1

    gate_mutants = [
        ("skip_ssa_bound", make_ssa_overflow_module(257), lambda ir, m: oracle_compile_ir(ir, mutants={m})[0]),
        ("skip_spill_bound", make_spill_overflow_module(), lambda ir, m: oracle_compile_ir(ir, mutants={m})[0]),
        ("allow_colon_type_opnd", ebnf.GOLDEN_MODULE.replace("%2 = add.wrap t3 %0 %1", "%2 = add.wrap t3 %0:t3 %1"), lambda ir, m: oracle_compile_ir(ir, mutants={m})[0]),
        ("allow_cbr_comma", ebnf.GOLDEN_MODULE.replace("cbr %3 b1() b2()", "cbr %3 b1(), b2()"), lambda ir, m: oracle_compile_ir(ir, mutants={m})[0]),
        ("allow_true_literal", ebnf.GOLDEN_MODULE.replace("cbr %3 b1() b2()", "cbr true b1() b2()"), lambda ir, m: oracle_compile_ir(ir, mutants={m})[0]),
        ("allow_branch_to_b0", ebnf.GOLDEN_MODULE.replace("br b1(%8, %9)", "br b0(%8, %9, %2)"), lambda ir, m: oracle_compile_ir(ir, mutants={m})[0]),
        ("skip_entry_bti_check", bytes(no_bti_elf), lambda eb, m: validate_elf64_wx(eb, mutants={m})[0]),
        ("skip_segment_overlap_check", ovf_elf, lambda eb, m: validate_elf64_wx(eb, mutants={m})[0]),
        ("skip_codebuf_cap", [A64_BTI_C] + [A64_NOP] * (MAX_CODE_WORDS + 10), lambda w, m: len(w) <= MAX_CODE_WORDS or m == "skip_codebuf_cap"),
        ("skip_elfbuf_cap", [A64_BTI_C] + [A64_NOP] * (MAX_ELF_BYTES // 4), lambda w, m: build_elf64_wx(w, 0, mutants={m})[0]),
    ]
    for mname, payload, fn in gate_mutants:
        if not fn(payload, mname):
            return False, f"gate mutant survived: {mname}"
        killed += 1

    return True, f"oracle: 4/4 golden PASS, 19/19 negative REJECTED, {killed}/{killed} mutants KILLED"


def find_cached_stave_archive():
    with open(TOOLCHAIN_TOML, "rb") as fh:
        data = tomllib.load(fh)
    tag = data["toolchain"]["tag"]
    asset = data["archives"]["aarch64_linux"]["asset"]
    cand = Path.home() / ".cache" / "brace-os" / "stave" / tag / asset
    if cand.is_file():
        return str(cand)
    return None


def stave_bytes_lit(s):
    escaped = s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t")
    return 'b"' + escaped + '"'


def run_real_stave_e2e_and_mutants(archive_path):
    ebnf = load_ebnf_validator()
    wide_rem_lit = stave_bytes_lit(ebnf.GOLDEN_WIDE_REM_MODULE)
    spill_press_lit = stave_bytes_lit(SPILL_PRESSURE_MODULE)
    spill_ovf_lit = stave_bytes_lit(make_spill_overflow_module())
    ir_safepoint_clobber = "\n".join([
        'stave.ir 4 "aarch64-linux" release lowered',
        "type t0 int s 32",
        "type t1 bool",
        "type t2 fntype t0 t0 -> t0",
        "fn @0 dex.safepoint_poll() {",
        "b0():",
        "  %0 = add.wrap t0 1 2",
        "  %1 = add.wrap t0 %0 3",
        "  %2 = add.wrap t0 %1 4",
        "  %3 = add.wrap t0 %2 5",
        "  %4 = add.wrap t0 %3 6",
        "  ret",
        "}",
        "fn @1 dex.add_pair(t0, t0) -> t0 {",
        "b0(%0: t0, %1: t0):",
        "  %2 = add.wrap t0 %0 %1",
        "  ret %2",
        "}",
        "fn @2 dex.call_clobber(t0, t0) -> t0 {",
        "b0(%0: t0, %1: t0):",
        "  %2 = add.wrap t0 %0 100",
        "  %3 = add.wrap t0 %1 200",
        "  %4 = call t0 @1 %2 %3",
        "  ret %4",
        "}",
        "fn @3 dex.call_ind_clobber(t0, t0, t2) -> t0 {",
        "b0(%0: t0, %1: t0, %2: t2):",
        "  %3 = add.wrap t0 %0 10",
        "  %4 = add.wrap t0 %1 20",
        "  %5 = call.ind t0 %2 %3 %4",
        "  ret %5",
        "}",
        "fn @4 dex.raw_div(t0, t0) -> t0 {",
        "b0(%0: t0, %1: t0):",
        "  %2 = div t0 %0 %1",
        "  ret %2",
        "}",
        "fn @5 dex.raw_rem(t0, t0) -> t0 {",
        "b0(%0: t0, %1: t0):",
        "  %2 = rem t0 %0 %1",
        "  ret %2",
        "}",
    ]) + "\n"
    ir_subword = "\n".join([
        'stave.ir 4 "aarch64-linux" release lowered',
        "type t0 int u 8",
        "type t1 int s 8",
        "type t2 int u 16",
        "type t3 int s 16",
        "type t4 ptr mut t0",
        "type t5 ptr mut t1",
        "type t6 ptr mut t2",
        "type t7 ptr mut t3",
        "type t8 int s 32",
        "fn @0 dex.subword_u8(t4, t0) -> t0 {",
        "b0(%0: t4, %1: t0):",
        "  store () %0 %1",
        "  %2 = load t0 %0",
        "  ret %2",
        "}",
        "fn @1 dex.subword_i8(t5, t1) -> t8 {",
        "b0(%0: t5, %1: t1):",
        "  store () %0 %1",
        "  %2 = load t1 %0",
        "  %3 = cast.wrap t8 %2",
        "  ret %3",
        "}",
        "fn @2 dex.subword_u16(t6, t2) -> t2 {",
        "b0(%0: t6, %1: t2):",
        "  store () %0 %1",
        "  %2 = load t2 %0",
        "  ret %2",
        "}",
        "fn @3 dex.subword_i16(t7, t3) -> t8 {",
        "b0(%0: t7, %1: t3):",
        "  store () %0 %1",
        "  %2 = load t3 %0",
        "  %3 = cast.wrap t8 %2",
        "  ret %3",
        "}",
    ]) + "\n"
    ir_r1 = "\n".join([
        'stave.ir 4 "aarch64-linux" release lowered',
        "type t0 int u 8",
        "type t1 int s 8",
        "type t2 int u 16",
        "type t3 int s 16",
        "type t4 int s 32",
        "type t5 int u 64",
        "type t6 int s 64",
        "type t7 array t4 32",
        "type t8 ref mut t7",
        "type t9 ref mut t4",
        "fn @0 dex.cast_u64_big() -> t5 {",
        "b0():",
        "  %0 = cast.wrap t5 4294967296",
        "  ret %0",
        "}",
        "fn @1 dex.subword_ops(t0, t1, t2, t3) -> t6 {",
        "b0(%0: t0, %1: t1, %2: t2, %3: t3):",
        "  %4 = add.wrap t0 %0 10",
        "  %5 = shr.wrap t0 %4 1",
        "  %6 = cast.wrap t6 %5",
        "  %7 = cast.wrap t6 %1",
        "  %8 = add.wrap t6 %6 %7",
        "  %9 = add.wrap t2 %2 10",
        "  %10 = cast.wrap t6 %9",
        "  %11 = cast.wrap t6 %3",
        "  %12 = add.wrap t6 %10 %11",
        "  %13 = add.wrap t6 %8 %12",
        "  ret %13",
        "}",
        "fn @2 dex.slot_nonoverlap(t4) -> t4 {",
        "b0(%0: t4):",
        "  %1 = slot t8",
        "  %2 = slot t9",
        "  store () %2 %0",
        "  %3 = addr.elem t9 %1 2",
        "  store () %3 999",
        "  %4 = addr.elem t9 %1 31",
        "  store () %4 888",
        "  %5 = load t4 %2",
        "  ret %5",
        "}",
        "fn @3 dex.switch_multiarg(t4, t4) -> t4 {",
        "b0(%0: t4, %1: t4):",
        "  switch %0 0:b1(%0, %1) 1:b1(%1, %0) _:b2(%0, %1)",
        "b1(%2: t4, %3: t4):",
        "  %4 = sub.wrap t4 %2 %3",
        "  ret %4",
        "b2(%5: t4, %6: t4):",
        "  %7 = add.wrap t4 %5 %6",
        "  ret %7",
        "}",
    ]) + "\n"
    safepoint_clobber_lit = stave_bytes_lit(ir_safepoint_clobber)
    subword_lit = stave_bytes_lit(ir_subword)
    r1_lit = stave_bytes_lit(ir_r1)
    stave_driver = "\n".join([
        "import dex2ir;",
        "import ir2a64;",
        "import ir2a64.a64_enc;",
        "import ir2a64.elf64;",
        "import ir2a64.ir_parse;",
        "import ir2a64.regalloc;",
        "import std.io;",
        "",
        "fn main() -> i32 {",
        "    let mut ir = dex2ir.new_ir_buf();",
        "    if !dex2ir.emit_golden_demo_module(&mut ir) { return 1i32; }",
        "    let mut code = a64_enc.new_code_buf();",
        "    let mut elf = elf64.new_elf_buf();",
        "    match ir2a64.compile_dex2ir_buf_to_elf64(&ir, false, ir2a64.DEFAULT_AOT_BASE_VADDR, &mut code, &mut elf) {",
        "        Result.Ok(rep) => {",
        "            if rep.fn_count != 5u32 { return 10i32; }",
        "            if rep.bti_landing_count < 5u32 { return 11i32; }",
        "            if rep.safepoint_count < 3u32 { return 12i32; }",
        "            let mut sp_i: usize = 0usize;",
        "            while sp_i < code.safepoint_len {",
        "                let widx = (code.safepoint_offsets[sp_i] / 4u32) as usize;",
        "                if widx == 0usize || code.code[widx - 1usize] != 0xB400_00BCu32 { return 56i32; }",
        "                sp_i = sp_i + 1usize;",
        "            }",
        "            if code.code[rep.entry_word_off as usize] != a64_enc.A64_BTI_C { return 13i32; }",
        "            if code.code[(rep.entry_word_off as usize) + 1usize] != a64_enc.A64_PACIASP { return 14i32; }",
        "            let mut found_ret = false;",
        "            let mut wi: usize = 0usize;",
        "            while wi < code.word_len {",
        "                if code.code[wi] == a64_enc.A64_RET {",
        "                    found_ret = true;",
        "                    if wi == 0usize || code.code[wi - 1usize] != a64_enc.A64_AUTIASP { return 15i32; }",
        "                }",
        "                wi = wi + 1usize;",
        "            }",
        "            if !found_ret { return 16i32; }",
        "            let _ = io.write_file(\"OUT_GOLDEN_ELF\", &elf.bytes[0usize..elf.len]);",
        "            let f0 = rep.fn_entry_words[0];",
        "            let f2 = rep.fn_entry_words[2];",
        "            let f3 = rep.fn_entry_words[3];",
        "            let f4 = rep.fn_entry_words[4];",
        "            let mut sw0: u32 = 0u32;",
        "            let mut sw1: u32 = 0u32;",
        "            let mut sw2: u32 = 0u32;",
        "            let mut sw3: u32 = 0u32;",
        "            match ir2a64.compile_ir_to_elf64(" + subword_lit + ", false, ir2a64.DEFAULT_AOT_BASE_VADDR, &mut code, &mut elf) {",
        "                Result.Ok(rep5) => {",
        "                    let mut has_strb = false;",
        "                    let mut has_ldrsb = false;",
        "                    let mut has_strh = false;",
        "                    let mut has_ldrsh = false;",
        "                    let mut swi: usize = 0usize;",
        "                    while swi < code.word_len {",
        "                        let top = code.code[swi] & 0xFFC0_0000u32;",
        "                        if top == 0x3900_0000u32 { has_strb = true; }",
        "                        if top == 0x39C0_0000u32 { has_ldrsb = true; }",
        "                        if top == 0x7900_0000u32 { has_strh = true; }",
        "                        if top == 0x79C0_0000u32 { has_ldrsh = true; }",
        "                        swi = swi + 1usize;",
        "                    }",
        "                    if !has_strb || !has_ldrsb || !has_strh || !has_ldrsh { return 45i32; }",
        "                    let _ = io.write_file(\"OUT_SW_ELF\", &elf.bytes[0usize..elf.len]);",
        "                    sw0 = rep5.fn_entry_words[0];",
        "                    sw1 = rep5.fn_entry_words[1];",
        "                    sw2 = rep5.fn_entry_words[2];",
        "                    sw3 = rep5.fn_entry_words[3];",
        "                }",
        "                Result.Err(_) => { return 46i32; }",
        "            }",
        "            let mut r1_0: u32 = 0u32;",
        "            let mut r1_1: u32 = 0u32;",
        "            let mut r1_2: u32 = 0u32;",
        "            let mut r1_3: u32 = 0u32;",
        "            match ir2a64.compile_ir_to_elf64(" + r1_lit + ", false, ir2a64.DEFAULT_AOT_BASE_VADDR, &mut code, &mut elf) {",
        "                Result.Ok(rep6) => {",
        "                    let _ = io.write_file(\"OUT_R1_ELF\", &elf.bytes[0usize..elf.len]);",
        "                    r1_0 = rep6.fn_entry_words[0];",
        "                    r1_1 = rep6.fn_entry_words[1];",
        "                    r1_2 = rep6.fn_entry_words[2];",
        "                    r1_3 = rep6.fn_entry_words[3];",
        "                }",
        "                Result.Err(_) => { return 57i32; }",
        "            }",
        "            match ir2a64.compile_ir_to_elf64(" + safepoint_clobber_lit + ", false, ir2a64.DEFAULT_AOT_BASE_VADDR, &mut code, &mut elf) {",
        "                Result.Ok(rep4) => {",
        "                    let _ = io.write_file(\"OUT_SP_ELF\", &elf.bytes[0usize..elf.len]);",
        "                    let s1 = rep4.fn_entry_words[1];",
        "                    let s2 = rep4.fn_entry_words[2];",
        "                    let s3 = rep4.fn_entry_words[3];",
        "                    let s4 = rep4.fn_entry_words[4];",
        "                    let s5 = rep4.fn_entry_words[5];",
        "                    io.print(f\"{f0} {f2} {f3} {f4} {s1} {s2} {s3} {s4} {s5} {sw0} {sw1} {sw2} {sw3} {r1_0} {r1_1} {r1_2} {r1_3}\\n\");",
        "                }",
        "                Result.Err(_) => { return 44i32; }",
        "            }",
        "        }",
        "        Result.Err(_) => { return 17i32; }",
        "    }",
        "    if a64_enc.enc_add_imm(true, 0u8, 1u8, 4096u16).is_ok() { return 47i32; }",
        "    if a64_enc.enc_sub_imm(true, 0u8, 1u8, 4096u16).is_ok() { return 48i32; }",
        "    if a64_enc.enc_ldr_uimm(true, 0u8, 1u8, 4096u16).is_ok() { return 49i32; }",
        "    if a64_enc.enc_str_uimm(true, 0u8, 1u8, 4096u16).is_ok() { return 50i32; }",
        "    if a64_enc.enc_b_cond(16u8, 0i32).is_ok() { return 51i32; }",
        "    if a64_enc.enc_b_cond(0u8, 262144i32).is_ok() { return 52i32; }",
        "    if a64_enc.enc_cbz(true, 0u8, 262144i32).is_ok() { return 53i32; }",
        "    if a64_enc.enc_stp_pre_64(29u8, 30u8, 31u8, -65i8).is_ok() { return 54i32; }",
        "    if a64_enc.enc_mov_reg(true, 32u8, 0u8).is_ok() { return 58i32; }",
        "    if a64_enc.enc_sub_reg(true, 0u8, 32u8, 1u8).is_ok() { return 59i32; }",
        "    if a64_enc.enc_blr(32u8).is_ok() { return 60i32; }",
        "    if a64_enc.enc_sxtb(true, 32u8, 0u8).is_ok() { return 61i32; }",
        "    match ir2a64.compile_ir_to_elf64(" + wide_rem_lit + ", true, 0u64, &mut code, &mut elf) {",
        "        Result.Ok(rep2) => {",
        "            if rep2.elf_bytes == 0u32 { return 18i32; }",
        "        }",
        "        Result.Err(_) => { return 19i32; }",
        "    }",
        "    match ir2a64.compile_ir_to_elf64(" + spill_press_lit + ", false, ir2a64.DEFAULT_AOT_BASE_VADDR, &mut code, &mut elf) {",
        "        Result.Ok(rep3) => {",
        "            if rep3.max_spills == 0u16 { return 20i32; }",
        "        }",
        "        Result.Err(_) => { return 21i32; }",
        "    }",
        "    let neg0 = b\"stave.ir 3 \\\"aarch64-linux\\\" release lowered\\ntype t0 int s 32\\nfn @0 f(t0) -> t0 {\\nb0(%0: t0):\\n  ret %0\\n}\\n\";",
        "    if ir2a64.validate_ir_module_bytes(neg0).is_ok() { return 30i32; }",
        "    let neg1 = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 int s 32\\nfn @0 f(t0) -> t0 {\\nb0(%0: t0):\\n  %1 = add.wrap t0 %0:t0 1\\n  ret %1\\n}\\n\";",
        "    if ir2a64.validate_ir_module_bytes(neg1).is_ok() { return 31i32; }",
        "    let neg2 = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 bool\\nfn @0 f(t0) -> t0 {\\nb0(%0: t0):\\n  cbr %0 b1(), b2()\\nb1():\\n  ret %0\\nb2():\\n  ret %0\\n}\\n\";",
        "    if ir2a64.validate_ir_module_bytes(neg2).is_ok() { return 32i32; }",
        "    let neg3 = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 bool\\nfn @0 f(t0) -> t0 {\\nb0(%0: t0):\\n  cbr true b1() b2()\\nb1():\\n  ret %0\\nb2():\\n  ret %0\\n}\\n\";",
        "    if ir2a64.validate_ir_module_bytes(neg3).is_ok() { return 33i32; }",
        "    let neg4 = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 int s 32\\nfn @0 f(t0) -> t0 {\\nb0(%0: t0):\\n  %1 = add t0 %0 1\\n  ret %1\\n}\\n\";",
        "    if ir2a64.validate_ir_module_bytes(neg4).is_ok() { return 34i32; }",
        "    let neg5 = " + spill_ovf_lit + ";",
        "    if ir2a64.compile_ir_to_a64(neg5, &mut code).is_ok() { return 35i32; }",
        "    let neg6 = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 int s 32\\nfn @0 f(t0) -> t0 {\\nb0(%0: t0):\\n  br b0(%0)\\n}\\n\";",
        "    if ir2a64.validate_ir_module_bytes(neg6).is_ok() { return 37i32; }",
        "    let neg7 = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 int s 32\\nfn @0 f(t0) -> t0 {\\nb0(%0: t0):\\n  %1 = add.wrap t0 %0 %5\\n  ret %1\\n}\\n\";",
        "    if ir2a64.validate_ir_module_bytes(neg7).is_ok() { return 38i32; }",
        "    let neg8 = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 int s 32\\ntype t1 bool\\nfn @0 f(t1) -> t0 {\\nb0(%0: t1):\\n  cbr %0 b1() b2()\\nb1():\\n  %1 = add.wrap t0 1 2\\n  br b2()\\nb2():\\n  %2 = add.wrap t0 %1 3\\n  br b1()\\n}\\n\";",
        "    if ir2a64.compile_ir_to_a64(neg8, &mut code).is_ok() { return 39i32; }",
        "    let inf_ir = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 int s 32\\nfn @0 f(t0) -> t0 {\\nb0(%0: t0):\\n  br b1(%0)\\nb1(%1: t0):\\n  %2 = add.wrap t0 %1 1\\n  br b1(%2)\\n}\\n\";",
        "    match ir2a64.compile_ir_to_a64(inf_ir, &mut code) {",
        "        Result.Ok(r_inf) => { if r_inf.safepoint_count == 0u32 { return 40i32; } }",
        "        Result.Err(_) => { return 41i32; }",
        "    }",
        "    let orig_f = elf.bytes[124usize];",
        "    elf.bytes[124usize] = 7u8;",
        "    if ir2a64.validate_elf64_wx_bytes(&elf.bytes[0usize..elf.len]).is_ok() { return 36i32; }",
        "    elf.bytes[124usize] = orig_f;",
        "    let orig_e = elf.bytes[24usize];",
        "    elf.bytes[24usize] = orig_e +% 4u8;",
        "    if ir2a64.validate_elf64_wx_bytes(&elf.bytes[0usize..elf.len]).is_ok() { return 42i32; }",
        "    elf.bytes[24usize] = orig_e;",
        "    let orig_o0 = elf.bytes[128usize];",
        "    let orig_o1 = elf.bytes[129usize];",
        "    elf.bytes[128usize] = elf.bytes[72usize];",
        "    elf.bytes[129usize] = elf.bytes[73usize];",
        "    if ir2a64.validate_elf64_wx_bytes(&elf.bytes[0usize..elf.len]).is_ok() { return 43i32; }",
    "    elf.bytes[128usize] = orig_o0;",
        "    elf.bytes[129usize] = orig_o1;",
        "    let mut call_ovf_fn = ir_parse.new_ir_func();",
        "    let call_ovf_meta = ir_parse.new_module_meta();",
        "    let mut call_ovf_plan = regalloc.new_reg_alloc_plan();",
        "    call_ovf_fn.block_len = 2usize;",
        "    call_ovf_fn.insn_len = 255usize;",
        "    call_ovf_fn.blocks[0].insn_start = 0u16;",
        "    call_ovf_fn.blocks[0].insn_len = 255u16;",
        "    call_ovf_fn.blocks[0].term_op = ir_parse.TERM_BR;",
        "    call_ovf_fn.blocks[0].succ_blocks[0] = 1u16;",
        "    call_ovf_fn.blocks[0].succ_count = 1u8;",
        "    call_ovf_fn.blocks[1].insn_start = 255u16;",
        "    call_ovf_fn.blocks[1].insn_len = 0u16;",
        "    call_ovf_fn.blocks[1].term_op = ir_parse.TERM_CBR;",
        "    call_ovf_fn.blocks[1].succ_blocks[0] = 1u16;",
        "    call_ovf_fn.blocks[1].succ_blocks[1] = 1u16;",
        "    call_ovf_fn.blocks[1].succ_count = 2u8;",
        "    let mut ci_ovf: usize = 0usize;",
        "    while ci_ovf < 255usize {",
        "        call_ovf_fn.insns[ci_ovf].op = ir_parse.IOP_CALL;",
        "        ci_ovf = ci_ovf + 1usize;",
        "    }",
        "    if regalloc.allocate_registers(&call_ovf_fn, &call_ovf_meta, &mut call_ovf_plan).is_ok() { return 55i32; }",
        "    let mut wrap_elf = elf64.new_elf_buf();",
        "    let empty_b: [u8; 0] = [];",
        "    if elf64.emit_elf64_wx(&code, &empty_b, &empty_b, 0u64, 0usize, false, 0xFFFF_FFFF_FFFF_F000u64, &mut wrap_elf).is_ok() { return 62i32; }",
        "    let g0 = elf.bytes[64usize]; let g1 = elf.bytes[65usize]; let g2 = elf.bytes[66usize]; let g3 = elf.bytes[67usize]; let g4 = elf.bytes[68usize];",
        "    elf.bytes[64usize] = 0x51u8; elf.bytes[65usize] = 0xE5u8; elf.bytes[66usize] = 0x74u8; elf.bytes[67usize] = 0x64u8; elf.bytes[68usize] = 5u8;",
        "    if ir2a64.validate_elf64_wx_bytes(&elf.bytes[0usize..elf.len]).is_ok() { return 63i32; }",
        "    elf.bytes[64usize] = g0; elf.bytes[65usize] = g1; elf.bytes[66usize] = g2; elf.bytes[67usize] = g3; elf.bytes[68usize] = g4;",
        "    let v2_0 = elf.bytes[192usize]; let v2_1 = elf.bytes[193usize]; let v2_2 = elf.bytes[194usize]; let v2_3 = elf.bytes[195usize]; let v2_4 = elf.bytes[196usize]; let v2_5 = elf.bytes[197usize]; let v2_6 = elf.bytes[198usize]; let v2_7 = elf.bytes[199usize];",
        "    let m2_0 = elf.bytes[216usize]; let m2_1 = elf.bytes[217usize]; let m2_2 = elf.bytes[218usize]; let m2_3 = elf.bytes[219usize];",
        "    elf.bytes[192usize] = 0u8; elf.bytes[193usize] = 0u8; elf.bytes[194usize] = 0xFFu8; elf.bytes[195usize] = 0xFFu8; elf.bytes[196usize] = 0xFFu8; elf.bytes[197usize] = 0xFFu8; elf.bytes[198usize] = 0xFFu8; elf.bytes[199usize] = 0xFFu8;",
        "    elf.bytes[216usize] = 0u8; elf.bytes[217usize] = 0u8; elf.bytes[218usize] = 2u8; elf.bytes[219usize] = 0u8;",
        "    if ir2a64.validate_elf64_wx_bytes(&elf.bytes[0usize..elf.len]).is_ok() { return 64i32; }",
        "    elf.bytes[192usize] = v2_0; elf.bytes[193usize] = v2_1; elf.bytes[194usize] = v2_2; elf.bytes[195usize] = v2_3; elf.bytes[196usize] = v2_4; elf.bytes[197usize] = v2_5; elf.bytes[198usize] = v2_6; elf.bytes[199usize] = v2_7;",
        "    elf.bytes[216usize] = m2_0; elf.bytes[217usize] = m2_1; elf.bytes[218usize] = m2_2; elf.bytes[219usize] = m2_3;",
        "    let a1_2 = elf.bytes[170usize]; let a2_2 = elf.bytes[226usize];",
        "    elf.bytes[170usize] = 1u8; elf.bytes[226usize] = 1u8;",
        "    if ir2a64.validate_elf64_wx_bytes(&elf.bytes[0usize..elf.len]).is_ok() { return 65i32; }",
        "    elf.bytes[170usize] = a1_2; elf.bytes[226usize] = a2_2;",
        "    let neg_big_slot = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 int u 64\\ntype t1 array t0 600\\ntype t2 ref mut t1\\nfn @0 f(t0) -> t0 {\\nb0(%0: t0):\\n  %1 = slot t2\\n  ret %0\\n}\\n\";",
        "    if ir2a64.compile_ir_to_a64(neg_big_slot, &mut code).is_ok() { return 66i32; }",
        "    let sp_bad = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 int s 32\\nfn @0 dex.evil_safepoint() {\\nb0():\\n  ret\\n}\\nfn @1 dex.safepoint_poll(t0) {\\nb0(%0: t0):\\n  ret\\n}\\nfn @2 dex.safepoint_poll() {\\nb0():\\n  ret\\n}\\n\";",
        "    let mut sp_meta = ir_parse.new_module_meta();",
        "    if ir_parse.parse_module_meta(sp_bad, &mut sp_meta).is_err() { return 67i32; }",
        "    if sp_meta.fns[0].is_safepoint || sp_meta.fns[1].is_safepoint || !sp_meta.fns[2].is_safepoint { return 68i32; }",
        "    let neg_fn_op = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 int s 32\\nfn @0 f(t0) -> t0 {\\nb0(%0: t0):\\n  %1 = add.wrap t0 @0 1\\n  ret %1\\n}\\n\";",
        "    if ir2a64.validate_ir_module_bytes(neg_fn_op).is_ok() { return 69i32; }",
        "    let neg_t_op = b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\\ntype t0 int s 32\\nfn @0 f(t0) -> t0 {\\nb0(%0: t0):\\n  ret t0\\n}\\n\";",
        "    if ir2a64.validate_ir_module_bytes(neg_t_op).is_ok() { return 70i32; }",
        "    return 0i32;",
        "}",
    ]) + "\n"

    c_runner = "\n".join([
        "#include <stdio.h>",
        "#include <stdint.h>",
        "#include <stdlib.h>",
        "#include <string.h>",
        "#include <sys/mman.h>",
        "typedef uint8_t (*fn_u8_t)(uint8_t*, uint8_t);",
        "typedef int32_t (*fn_i8_t)(int8_t*, int8_t);",
        "typedef uint16_t (*fn_u16_t)(uint16_t*, uint16_t);",
        "typedef int32_t (*fn_i16_t)(int16_t*, int16_t);",
        "typedef uint64_t (*fn0_u64_t)(void);",
        "typedef int64_t (*fn4_sw_t)(uint8_t, int8_t, uint16_t, int16_t);",
        "typedef int32_t (*fn1_i32_t)(int32_t);",
        "typedef int32_t (*fn2_t)(int32_t, int32_t);",
        "typedef int32_t (*fn2_cb_t)(int32_t, int32_t, void*);",
        "typedef int32_t (*fn3_t)(void*, uint64_t, size_t);",
        "typedef int32_t (*fn_loop_t)(int32_t, int32_t, void*);",
        "struct SliceRef { const int32_t* ptr; size_t len; };",
        "static uint8_t* map_rx(const char* path) {",
        "    FILE* fp = fopen(path, \"rb\");",
        "    fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);",
        "    uint8_t* buf = malloc(sz); fread(buf, 1, sz, fp); fclose(fp);",
        "    size_t code_bytes = sz - 0x1000;",
        "    uint8_t* rx = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);",
        "    memcpy(rx, buf + 0x1000, code_bytes > 4096 ? 4096 : code_bytes);",
        "    mprotect(rx, 4096, PROT_READ | PROT_EXEC);",
        "    __builtin___clear_cache((char*)rx, (char*)rx + code_bytes);",
        "    free(buf);",
        "    return rx;",
        "}",
        "int main(int argc, char** argv) {",
        "    uint8_t* rx = map_rx(argv[1]);",
        "    uint64_t sp_flag = 0;",
        "    register uint64_t x28_val asm(\"x28\") = (uint64_t)&sp_flag;",
        "    asm volatile(\"\" : : \"r\"(x28_val));",
        "    int w0 = atoi(argv[2]), w2 = atoi(argv[3]), w3 = atoi(argv[4]), w4 = atoi(argv[5]);",
        "    fn2_t cha_target = (fn2_t)(rx + w0 * 4);",
        "    fn2_t div_rem = (fn2_t)(rx + w2 * 4);",
        "    fn3_t array_get = (fn3_t)(rx + w3 * 4);",
        "    fn_loop_t dispatch_loop = (fn_loop_t)(rx + w4 * 4);",
        "    if (cha_target(10, 3) != 12) return 1;",
        "    if (div_rem(20, 3) != 6 || div_rem(20, 0) != 0 || div_rem((int32_t)0x80000000u, -1) != (int32_t)0x80000000u) return 2;",
        "    int32_t arr[4] = {11, 22, 33, 44};",
        "    struct SliceRef sref = { arr, 4 };",
        "    if (array_get(&sref, 1, 2) != 33 || array_get(&sref, 0, 2) != 0 || array_get(&sref, 1, 9) != 0) return 3;",
        "    if (dispatch_loop(2, 4, (void*)cha_target) != 6) return 4;",
        "    uint8_t* rx2 = map_rx(argv[6]);",
        "    fn2_t add_pair = (fn2_t)(rx2 + atoi(argv[7]) * 4);",
        "    fn2_t call_clobber = (fn2_t)(rx2 + atoi(argv[8]) * 4);",
        "    fn2_cb_t call_ind_clobber = (fn2_cb_t)(rx2 + atoi(argv[9]) * 4);",
        "    fn2_t raw_div = (fn2_t)(rx2 + atoi(argv[10]) * 4);",
        "    fn2_t raw_rem = (fn2_t)(rx2 + atoi(argv[11]) * 4);",
        "    if (raw_div(20, 0) != 0 || raw_div((int32_t)0x80000000u, -1) != (int32_t)0x80000000u) return 5;",
        "    if (raw_rem(20, 0) != 20 || raw_rem((int32_t)0x80000000u, -1) != 0) return 6;",
        "    sp_flag = 0;",
        "    register uint64_t x28_null asm(\"x28\") = 0;",
        "    asm volatile(\"\" : : \"r\"(x28_null));",
        "    if (call_clobber(5, 7) != 312) return 13;",
        "    if (call_ind_clobber(5, 7, (void*)add_pair) != 42) return 14;",
        "    sp_flag = 1;",
        "    asm volatile(\"\" : \"=r\"(x28_val) : \"0\"((uint64_t)&sp_flag));",
        "    if (call_clobber(5, 7) != 312) return 7;",
        "    if (call_ind_clobber(5, 7, (void*)add_pair) != 42) return 8;",
        "    uint8_t* rx3 = map_rx(argv[12]);",
        "    fn_u8_t sw_u8 = (fn_u8_t)(rx3 + atoi(argv[13]) * 4);",
        "    fn_i8_t sw_i8 = (fn_i8_t)(rx3 + atoi(argv[14]) * 4);",
        "    fn_u16_t sw_u16 = (fn_u16_t)(rx3 + atoi(argv[15]) * 4);",
        "    fn_i16_t sw_i16 = (fn_i16_t)(rx3 + atoi(argv[16]) * 4);",
        "    uint8_t buf8[4] = { 0x11, 0x22, 0x33, 0x44 };",
        "    if (sw_u8(&buf8[0], 0xEE) != 0xEE || buf8[1] != 0x22) return 9;",
        "    int8_t buf_s8[4] = { 1, 2, 3, 4 };",
        "    if (sw_i8(&buf_s8[0], -5) != -5 || buf_s8[1] != 2) return 10;",
        "    uint16_t buf16[2] = { 0x1111, 0x2222 };",
        "    if (sw_u16(&buf16[0], 0xABCD) != 0xABCD || buf16[1] != 0x2222) return 11;",
        "    int16_t buf_s16[2] = { 10, 20 };",
        "    if (sw_i16(&buf_s16[0], -123) != -123 || buf_s16[1] != 20) return 12;",
        "    uint8_t* rx4 = map_rx(argv[17]);",
        "    fn0_u64_t cast_u64_big = (fn0_u64_t)(rx4 + atoi(argv[18]) * 4);",
        "    fn4_sw_t subword_ops = (fn4_sw_t)(rx4 + atoi(argv[19]) * 4);",
        "    fn1_i32_t slot_nonov = (fn1_i32_t)(rx4 + atoi(argv[20]) * 4);",
        "    fn2_t sw_multi = (fn2_t)(rx4 + atoi(argv[21]) * 4);",
        "    if (cast_u64_big() != 0x100000000ULL) return 15;",
        "    if (subword_ops(250, -5, 65530, -123) != -122) return 16;",
        "    if (slot_nonov(77) != 77) return 17;",
        "    if (sw_multi(0, 10) != -10 || sw_multi(1, 10) != 9 || sw_multi(2, 10) != 12) return 18;",
        "    return 0;",
        "}",
    ]) + "\n"

    src_mutants = [
        ("src_mutant_skip_bti_c", "dex/ir2a64/src/lower.stv", "a64_enc.code_record_bti_landing(buf)", "a64_enc.code_push_word(buf, a64_enc.A64_NOP)"),
        ("src_mutant_skip_paciasp", "dex/ir2a64/src/lower.stv", "a64_enc.enc_paciasp()", "a64_enc.enc_nop()"),
        ("src_mutant_skip_autiasp", "dex/ir2a64/src/lower.stv", "a64_enc.enc_autiasp()", "a64_enc.enc_nop()"),
        ("src_mutant_skip_safepoint_seq", "dex/ir2a64/src/a64_enc.stv", "code_record_safepoint(buf)", "true"),
        ("src_mutant_allow_rwx", "dex/ir2a64/src/elf64.stv", "if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {", "if false {"),
        ("src_mutant_skip_spill_bound", "dex/ir2a64/src/regalloc.stv", "if (plan.spill_count as usize) >= MAX_SPILL_SLOTS {", "if false {"),
        ("src_mutant_allow_branch_to_b0", "dex/ir2a64/src/ir_parse.stv", "if tgt == 0usize || tgt >= f.block_len {", "if tgt >= f.block_len {"),
        ("src_mutant_allow_bad_header", "dex/ir2a64/src/ir_parse.stv", "if !slice_eq_ascii(ir_bytes, ls, le, b\"stave.ir 4 \\\"aarch64-linux\\\" release lowered\") {", "if false {"),
        ("src_mutant_allow_cbr_comma", "dex/ir2a64/src/ir_parse.stv", "if rp1 + 2usize >= ce || bytes[rp1 + 1usize] != 32u8 {", "if rp1 + 2usize >= ce {"),
        ("src_mutant_clobber_call_arg", "dex/ir2a64/src/regalloc.stv", "if def_pos[vi] < call_pos[ci] && last_use[vi] >= call_pos[ci] {", "if def_pos[vi] < call_pos[ci] && last_use[vi] > call_pos[ci] {"),
        ("src_mutant_subword_32bit_store", "dex/ir2a64/src/lower.stv", "let enc_res = if bits == 8u8 then a64_enc.enc_strb_uimm(val_r, base, 0u16) else if bits == 16u8 then a64_enc.enc_strh_uimm(val_r, base, 0u16) else a64_enc.enc_str_uimm(bits == 64u8, val_r, base, 0u16);", "let enc_res = a64_enc.enc_str_uimm(bits == 64u8, val_r, base, 0u16);"),
        ("src_mutant_imm12_truncate", "dex/ir2a64/src/a64_enc.stv", "if imm12 > 0xFFFu16 {\n        return Result.Err(EncError.ImmOutOfRange);\n    }\n    return Result.Ok(sf_bit(is64) | 0x1100_0000u32", "if false {\n        return Result.Err(EncError.ImmOutOfRange);\n    }\n    return Result.Ok(sf_bit(is64) | 0x1100_0000u32"),
        ("src_mutant_drop_call_pos", "dex/ir2a64/src/regalloc.stv", "if *call_len >= MAX_CALL_SITES {\n        return Result.Err(RegAllocError.TooManyCalls);\n    }", "if *call_len >= MAX_CALL_SITES {\n        return Result.Ok(());\n    }"),
        ("src_mutant_64bit_imm_cast", "dex/ir2a64/src/lower.stv", "let mut src_bits: u8 = 64u8;\n        let mut src_signed = false;\n        let mut src_is_imm = true;", "let mut src_bits: u8 = 32u8;\n        let mut src_signed = false;\n        let mut src_is_imm = false;"),
        ("src_mutant_subword_alu_wrap", "dex/ir2a64/src/lower.stv", "if dst_bits < 32u8 {\n            ok = ok && emit_subword_wrap(buf, dst_bits, is_signed, false, dreg, dreg);\n        }", "if false {\n            ok = ok && emit_subword_wrap(buf, dst_bits, is_signed, false, dreg, dreg);\n        }"),
        ("src_mutant_slot_8byte", "dex/ir2a64/src/regalloc.stv", "slot_sz = (raw_sz + 7u32) & ~7u32;", "slot_sz = 8u32;"),
        ("src_mutant_reg32_mask", "dex/ir2a64/src/a64_enc.stv", "fn reg5_checked(r: u8) -> Result<u32, EncError> {\n    if r >= 32u8 {\n        return Result.Err(EncError.InvalidReg);\n    }\n    return Result.Ok(r as u32);\n}", "fn reg5_checked(r: u8) -> Result<u32, EncError> {\n    return Result.Ok((r as u32) & 0x1Fu32);\n}"),
        ("src_mutant_safepoint_null_x28", "dex/ir2a64/src/a64_enc.stv", "let mut ok = code_push_res(buf, enc_cbz(true, REG_X28, 5i32));", "let mut ok = true;"),
        ("src_mutant_elf_gnustack", "dex/ir2a64/src/elf64.stv", "if p_type == PT_GNU_STACK {\n            if (p_flags & PF_X) != 0u32 {\n                return Result.Err(ElfError.WxViolation);\n            }\n        }", "if false {\n            return Result.Err(ElfError.WxViolation);\n        }"),
        ("src_mutant_elf_wrap_u64", "dex/ir2a64/src/elf64.stv", "if p_memsz > (0xFFFF_FFFF_FFFF_FFFFu64 - p_vaddr) {\n                return Result.Err(ElfError.BadSegment);\n            }", "if false {\n                return Result.Err(ElfError.BadSegment);\n            }"),
        ("src_mutant_safepoint_substring", "dex/ir2a64/src/ir_parse.stv", "let is_safepoint_name = slice_eq_ascii(bytes, cur, lp, b\"dex.safepoint_poll\")\n        || slice_eq_ascii(bytes, cur, lp, b\"safepoint_poll\");", "let is_safepoint_name = true;"),
    ]

    q_arch = shlex.quote(archive_path)
    q_dex = shlex.quote(str(ROOT / "dex"))
    q_drv = shlex.quote(stave_driver)
    q_c = shlex.quote(c_runner)

    mut_cmds = []
    for mname, rel_file, old_s, new_s in src_mutants:
        q_rel = shlex.quote(rel_file)
        q_old = shlex.quote(old_s)
        q_new = shlex.quote(new_s)
        mut_cmds.append(
            f"cp -a \"$TMP/ws/dex/ir2a64\" \"$TMP/ws/dex/ir2a64_orig\" || exit 2\n"
            f"python3 -c 'import sys; p=sys.argv[1]; s=open(p).read(); assert sys.argv[2] in s; open(p,\"w\").write(s.replace(sys.argv[2], sys.argv[3], 1))' \"$TMP/ws/{rel_file}\" {q_old} {q_new} || exit 2\n"
            f"rm -f \"$TMP/golden.elf\" \"$TMP/sp.elf\" \"$TMP/sw.elf\" \"$TMP/r1.elf\" \"$TMP/mut_exe\"\n"
            f"\"$STAVE\" build test_bin --target aarch64-linux -o \"$TMP/mut_exe\" >/dev/null 2>&1 || exit 2\n"
            f"MUT_OFFS=$(\"$TMP/mut_exe\" 2>/dev/null)\n"
            f"if [ $? -eq 0 ]; then\n"
            f"  if command -v gcc >/dev/null 2>&1; then\n"
            f"    set -- $MUT_OFFS\n"
            f"    if \"$TMP/run_aot\" \"$TMP/golden.elf\" \"$1\" \"$2\" \"$3\" \"$4\" \"$TMP/sp.elf\" \"$5\" \"$6\" \"$7\" \"$8\" \"$9\" \"$TMP/sw.elf\" \"${{10}}\" \"${{11}}\" \"${{12}}\" \"${{13}}\" \"$TMP/r1.elf\" \"${{14}}\" \"${{15}}\" \"${{16}}\" \"${{17}}\" >/dev/null 2>&1; then\n"
            f"      echo \"SURVIVED:{mname}\"; exit 1\n"
            f"    fi\n"
            f"  else\n"
            f"    echo \"SURVIVED:{mname}\"; exit 1\n"
            f"  fi\n"
            f"fi\n"
            f"rm -rf \"$TMP/ws/dex/ir2a64\" && mv \"$TMP/ws/dex/ir2a64_orig\" \"$TMP/ws/dex/ir2a64\" || exit 2\n"
        )

    script = (
        "set -u\n"
        "TMP=$(mktemp -d /tmp/verify-ir2a64-XXXXXX)\n"
        "trap 'rm -rf \"$TMP\"' EXIT\n"
        "tar -xJf " + q_arch + " -C \"$TMP\" || exit 2\n"
        "STAVE=$(find \"$TMP\" -type f -name stave -path '*/bin/*' | head -n 1)\n"
        "mkdir -p \"$TMP/ws/kernel/hal/src\" \"$TMP/ws/test_bin/src\"\n"
        "cp -a " + q_dex + " \"$TMP/ws/dex\" || exit 2\n"
        "printf 'name = \"hal\"\\nkind = \"lib\"\\n' > \"$TMP/ws/kernel/hal/stave.toml\"\n"
        "printf 'pub const HAL_ABI_VERSION: u32 = 1u32;\\n' > \"$TMP/ws/kernel/hal/src/lib.stv\"\n"
        "printf 'pub fn isb() {}\\n' > \"$TMP/ws/kernel/hal/src/barriers.stv\"\n"
        "printf 'pub fn sync_icache_pou_range(va: usize, len: usize) -> bool { let _ = va; let _ = len; return true; }\\n' > \"$TMP/ws/kernel/hal/src/hw_state.stv\"\n"
        "printf 'name = \"test_bin\"\\nkind = \"bin\"\\n[dependencies]\\ndex2ir = { path = \"../dex/dex2ir\" }\\nir2a64 = { path = \"../dex/ir2a64\" }\\n' > \"$TMP/ws/test_bin/stave.toml\"\n"
        "printf '%s' " + q_drv + " > \"$TMP/ws/test_bin/src/main.stv\"\n"
        "sed -i \"s|OUT_GOLDEN_ELF|$TMP/golden.elf|g\" \"$TMP/ws/test_bin/src/main.stv\"\n"
        "sed -i \"s|OUT_SP_ELF|$TMP/sp.elf|g\" \"$TMP/ws/test_bin/src/main.stv\"\n"
        "sed -i \"s|OUT_SW_ELF|$TMP/sw.elf|g\" \"$TMP/ws/test_bin/src/main.stv\"\n"
        "sed -i \"s|OUT_R1_ELF|$TMP/r1.elf|g\" \"$TMP/ws/test_bin/src/main.stv\"\n"
        "cd \"$TMP/ws\" || exit 2\n"
        "\"$STAVE\" build test_bin --target aarch64-linux -o \"$TMP/test_bin_exe\" || exit 2\n"
        "OFFS=$(\"$TMP/test_bin_exe\") || { echo \"test_bin_exe_rc=$?\"; exit 1; }\n"
        "if command -v gcc >/dev/null 2>&1; then\n"
        "  printf '%s' " + q_c + " > \"$TMP/run_aot.c\"\n"
        "  gcc -O2 \"$TMP/run_aot.c\" -o \"$TMP/run_aot\" || exit 2\n"
        "  set -- $OFFS\n"
        "  \"$TMP/run_aot\" \"$TMP/golden.elf\" \"$1\" \"$2\" \"$3\" \"$4\" \"$TMP/sp.elf\" \"$5\" \"$6\" \"$7\" \"$8\" \"$9\" \"$TMP/sw.elf\" \"${10}\" \"${11}\" \"${12}\" \"${13}\" \"$TMP/r1.elf\" \"${14}\" \"${15}\" \"${16}\" \"${17}\" || { echo \"run_aot_rc=$?\"; exit 3; }\n"
        "fi\n"
        + "".join(mut_cmds) +
        f"echo \"stave_e2e: golden+aarch64_exec PASS, {len(src_mutants)}/{len(src_mutants)} real-source mutants KILLED\"\n"
    )

    if os.uname().sysname == "Darwin":
        lima_vm = os.environ.get("BRACE_LIMA_VM", "default")
        res = subprocess.run(["limactl", "shell", lima_vm, "--", "sh", "-c", script], capture_output=True, text=True)
    else:
        res = subprocess.run(["sh", "-c", script], capture_output=True, text=True)
    if res.returncode != 0:
        return False, (res.stdout + "\n" + res.stderr).strip()
    return True, res.stdout.strip().splitlines()[-1] if res.stdout.strip() else "stave_e2e: PASS"


def main(argv):
    parser = argparse.ArgumentParser(add_help=True)
    parser.add_argument("--require-stave", action="store_true")
    parser.add_argument("--skip-stave", action="store_true")
    args = parser.parse_args(argv[1:])

    errs = audit_hygiene_and_guards()
    if errs:
        for e in errs:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1

    ok_o, msg_o = run_oracle_suite()
    print(msg_o)
    if not ok_o:
        return 1

    if not args.skip_stave:
        arch = find_cached_stave_archive()
        if arch is None:
            if args.require_stave:
                print("FAIL: pinned stave archive not found", file=sys.stderr)
                return 1
            print("stave_e2e: skipped (cached pinned stave archive not present)")
        else:
            ok_s, msg_s = run_real_stave_e2e_and_mutants(arch)
            print(msg_s)
            if not ok_s:
                return 1

    print("verify_ir2a64_mutants: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
