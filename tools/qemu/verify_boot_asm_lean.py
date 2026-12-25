import argparse
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
BOOT_DIR = os.path.join(ROOT, "boot")
LEAN_FILE = os.path.join(ROOT, "formal-kernel", "BraceKernel", "BootAsmProofs.lean")
FORMAL_DIR = os.path.join(ROOT, "formal-kernel")
LINKER_SCRIPT = os.path.join(BOOT_DIR, "link.ld")
HASH = chr(35)
SLASH2 = chr(47) + chr(47)
STAR_OPEN = chr(47) + chr(42)
STAR_CLOSE = chr(42) + chr(47)
DASH2 = chr(45) + chr(45)
SLASH_DASH = chr(47) + chr(45)
SLASH_DASH2 = chr(47) + chr(45) + chr(45)

SYM_LEAN_TO_ELF = {
    "textBoot": ".text.boot",
    "stackTop": "__stack_top",
    "ptPoolStart": "__pt_pool_start",
    "ptPoolEnd": "__pt_pool_end",
    "rxStart": "__rx_start",
    "rxEnd": "__rx_end",
    "roStart": "__ro_start",
    "roEnd": "__ro_end",
    "rwStart": "__rw_start",
    "rwEnd": "__rw_end",
    "stackGuard": "__stack_guard",
    "secStackGuard1": "__sec_stack_guard1",
    "el0CodeStart": "__el0_code_start",
    "kernelEntry": "kernel_entry",
    "vectorsBase": "__vectors_base",
    "percpu0Base": "__percpu0_base",
    "percpu0End": "__percpu0_end",
    "bssStart": "__bss_start",
    "bssEnd": "__bss_end",
    "el1TrapDispatch": "el1_trap_dispatch",
}

KIND_LEAN_TO_ELF = {
    "adrPrelPgHi21": 275,
    "addAbsLo12Nc": 277,
    "call26": 283,
    "abs64": 257,
}

BANNED_LEAN_TOKENS = [
    DASH2,
    SLASH_DASH,
    SLASH_DASH2,
    SLASH2,
    STAR_OPEN,
    STAR_CLOSE,
    HASH + "eval",
    HASH + "check",
    HASH + "print",
    HASH + "reduce",
    HASH + "!",
]

BANNED_LEAN_WORDS = [
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "bv_decide",
    "extern",
    "implemented_by",
    "unsafe",
    "noncomputable",
    "partial",
    "opaque",
    "Mathlib",
    "csimp",
    "run_cmd",
    "run_elab",
]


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
        os.path.expanduser(os.path.join("~", "opt", "lean", "bin")),
        os.path.expanduser(os.path.join("~", ".elan", "bin")),
    ])
    for name in candidates:
        found = shutil.which(name, path=search_path)
        if found:
            return found
    raise RuntimeError(f"Required tool not found ({env_name}): tried {candidates}")


def run_cmd(cmd):
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(
            f"Command failed ({res.returncode}): {' '.join(cmd)}\nstdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    return res


def parse_obj_sec_and_relas(path, sec_name):
    with open(path, "rb") as f:
        data = f.read()
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise RuntimeError(f"Expected ELF64 little-endian object: {path}")
    e_shoff = struct.unpack_from("<Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
    shstr_off = struct.unpack_from("<Q", data, e_shoff + e_shstrndx * e_shentsize + 24)[0]

    def gstr(base, idx):
        end = data.find(b"\x00", base + idx)
        return data[base + idx:end].decode("utf-8", errors="replace")

    secs = []
    smap = {}
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign, sh_entsize = struct.unpack_from("<IIQQQQIIQQ", data, off)
        name = gstr(shstr_off, sh_name)
        info = {
            "name": name,
            "type": sh_type,
            "flags": sh_flags,
            "addr": sh_addr,
            "off": sh_offset,
            "size": sh_size,
            "link": sh_link,
            "entsize": sh_entsize,
        }
        secs.append(info)
        smap[name] = info
        if name != sec_name and sh_size > 0 and (sh_flags & 0x6) != 0:
            raise RuntimeError(f"Unexpected alloc/exec section {name} (flags=0x{sh_flags:x}) in {path}")

    symsec = next(s for s in secs if s["type"] == 2)
    strbase = secs[symsec["link"]]["off"]
    sym_count = divmod(symsec["size"], symsec["entsize"])[0]
    syms = []
    for i in range(sym_count):
        off = symsec["off"] + i * symsec["entsize"]
        st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from("<IBBHQQ", data, off)
        sname = gstr(strbase, st_name)
        if not sname and st_shndx < len(secs) and (st_info & 0xF) == 3:
            sname = secs[st_shndx]["name"]
        syms.append(sname)

    if sec_name not in smap:
        raise RuntimeError(f"Missing section {sec_name} in {path}")
    sec = smap[sec_name]
    raw = data[sec["off"]:sec["off"] + sec["size"]]
    rsec = smap.get(".rela" + sec_name)
    relas = []
    if rsec is not None:
        rcount = divmod(rsec["size"], rsec["entsize"])[0]
        for i in range(rcount):
            off = rsec["off"] + i * rsec["entsize"]
            r_off, r_info, r_addend = struct.unpack_from("<QQq", data, off)
            relas.append((r_off, r_info & 0xFFFFFFFF, syms[r_info >> 32], r_addend))
    return raw, relas


def parse_elf_syms_and_text(path):
    with open(path, "rb") as f:
        data = f.read()
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise RuntimeError(f"Expected ELF64 little-endian executable: {path}")
    e_entry = struct.unpack_from("<Q", data, 24)[0]
    e_shoff = struct.unpack_from("<Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
    shstr_off = struct.unpack_from("<Q", data, e_shoff + e_shstrndx * e_shentsize + 24)[0]

    def gstr(base, idx):
        end = data.find(b"\x00", base + idx)
        return data[base + idx:end].decode("utf-8", errors="replace")

    secs = []
    smap = {}
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign, sh_entsize = struct.unpack_from("<IIQQQQIIQQ", data, off)
        info = {
            "name": gstr(shstr_off, sh_name),
            "type": sh_type,
            "addr": sh_addr,
            "off": sh_offset,
            "size": sh_size,
            "link": sh_link,
            "entsize": sh_entsize,
        }
        secs.append(info)
        smap[info["name"]] = info

    symsec = next(s for s in secs if s["type"] == 2)
    strbase = secs[symsec["link"]]["off"]
    sym_count = divmod(symsec["size"], symsec["entsize"])[0]
    syms = {}
    for i in range(sym_count):
        off = symsec["off"] + i * symsec["entsize"]
        st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from("<IBBHQQ", data, off)
        sname = gstr(strbase, st_name)
        if sname:
            syms[sname] = st_value

    tsec = smap[".text"]
    return syms, e_entry, tsec["addr"], data[tsec["off"]:tsec["off"] + tsec["size"]]


def parse_lean_word_def(text, name):
    pat = re.compile(rf"(?m)^def\s+{re.escape(name)}\s*:\s*List\s*\(BitVec\s+32\)\s*:=\s*\[(.*?)\]", re.S)
    matches = list(pat.finditer(text))
    if len(matches) != 1:
        raise RuntimeError(f"Expected exactly 1 Lean word list def {name}, found {len(matches)}")
    inner = matches[0].group(1).strip()
    if not inner:
        return []
    parts = [p.strip() for p in inner.split(",")]
    word_pat = re.compile(rf"^0x([0-9a-fA-F]+){re.escape(HASH)}32$")
    out = []
    for p in parts:
        wm = word_pat.fullmatch(p)
        if not wm:
            raise RuntimeError(f"Malformed word token in {name}: {p!r}")
        out.append(int(wm.group(1), 16))
    return out


def parse_lean_reloc_def(text, name):
    pat = re.compile(rf"(?m)^def\s+{re.escape(name)}\s*:\s*List\s+BootRelocEntry\s*:=\s*\[(.*?)\]", re.S)
    matches = list(pat.finditer(text))
    if len(matches) != 1:
        raise RuntimeError(f"Expected exactly 1 Lean reloc list def {name}, found {len(matches)}")
    body = matches[0].group(1).strip()
    if not body:
        return []
    entry_pat = re.compile(
        r"\{\s*offset\s*:=\s*(0x[0-9a-fA-F]+|\d+),\s*"
        r"kind\s*:=\s*\.([a-zA-Z0-9_]+),\s*"
        r"symbol\s*:=\s*\.([a-zA-Z0-9_]+),\s*"
        r"addend\s*:=\s*(0x[0-9a-fA-F]+|\d+)\s*\}"
    )
    out = []
    pos = 0
    for em in entry_pat.finditer(body):
        sep = body[pos:em.start()].strip()
        if pos == 0:
            if sep != "":
                raise RuntimeError(f"Unexpected prefix in {name}: {sep!r}")
        elif sep != ",":
            raise RuntimeError(f"Unexpected separator in {name}: {sep!r}")
        off_s, kind_s, sym_s, add_s = em.groups()
        if kind_s not in KIND_LEAN_TO_ELF:
            raise RuntimeError(f"Unknown Lean reloc kind: {kind_s}")
        if sym_s not in SYM_LEAN_TO_ELF:
            raise RuntimeError(f"Unknown Lean reloc symbol: {sym_s}")
        out.append((int(off_s, 0), KIND_LEAN_TO_ELF[kind_s], SYM_LEAN_TO_ELF[sym_s], int(add_s, 0)))
        pos = em.end()
    tail = body[pos:].strip()
    if tail not in ("", ","):
        raise RuntimeError(f"Unexpected trailing text in {name}: {tail!r}")
    if not out:
        raise RuntimeError(f"Failed to parse entries in {name}")
    return out


def parse_lean_boot_layout(text, name="selftestBootLayout"):
    pat = re.compile(rf"(?m)^def\s+{re.escape(name)}\s*:\s*BootSymbolLayout\s*:=\s*\{{(.*?)\}}", re.S)
    matches = list(pat.finditer(text))
    if len(matches) != 1:
        raise RuntimeError(f"Expected exactly 1 Lean layout def {name}, found {len(matches)}")
    field_pat = re.compile(rf"^\s*([a-zA-Z0-9_]+)\s*:=\s*0x([0-9a-fA-F]+){re.escape(HASH)}64\s*$")
    out = {}
    for raw_ln in matches[0].group(1).splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        fm = field_pat.fullmatch(ln)
        if not fm:
            raise RuntimeError(f"Malformed field in {name}: {ln!r}")
        k, v = fm.group(1), int(fm.group(2), 16)
        if k in out:
            raise RuntimeError(f"Duplicate field in {name}: {k}")
        out[k] = v
    if set(out.keys()) != set(SYM_LEAN_TO_ELF.keys()):
        raise RuntimeError(f"{name} field set mismatch: got={sorted(out.keys())} expected={sorted(SYM_LEAN_TO_ELF.keys())}")
    return out


def check_lean_hygiene(text):
    for tok in BANNED_LEAN_TOKENS:
        if tok in text:
            raise RuntimeError(f"Forbidden token in BootAsmProofs.lean: {tok!r}")
    if re.search(r"\bset_option\s+autoImplicit\s+true\b", text):
        raise RuntimeError("Forbidden 'set_option autoImplicit true' in BootAsmProofs.lean")
    for w in BANNED_LEAN_WORDS:
        if re.search(rf"\b{re.escape(w)}\b", text):
            raise RuntimeError(f"Forbidden Lean keyword in BootAsmProofs.lean: {w}")
    pub_thms = re.findall(r"(?m)^theorem\s+([a-zA-Z0-9_']+)\b", text)
    if len(pub_thms) < 150:
        raise RuntimeError(f"Expected >= 150 public theorems in BootAsmProofs.lean, found {len(pub_thms)}")
    return len(pub_thms)


def apply_adrp(w, pc, sym_val):
    delta = ((sym_val & ~0xFFF) - (pc & ~0xFFF)) & 0xFFFFFFFFFFFFFFFF
    imm21 = (delta >> 12) & 0x1FFFFF
    return (w & 0x9F00001F) | ((imm21 & 3) << 29) | (((imm21 >> 2) & 0x7FFFF) << 5)


def apply_add_lo12(w, sym_val):
    return (w & 0xFFC003FF) | ((sym_val & 0xFFF) << 10)


def apply_call26(w, pc, sym_val):
    delta = (sym_val - pc) & 0xFFFFFFFFFFFFFFFF
    return (w & 0xFC000000) | ((delta >> 2) & 0x03FFFFFF)


def apply_adr(rd, pc, sym_val):
    delta = (sym_val - pc) & 0xFFFFFFFFFFFFFFFF
    imm21 = delta & 0x1FFFFF
    return 0x10000000 | ((imm21 & 3) << 29) | (((imm21 >> 2) & 0x7FFFF) << 5) | (rd & 0x1F)


def in_adr_range(pc, sym_val):
    d = (sym_val - pc) & 0xFFFFFFFFFFFFFFFF
    if d >= (1 << 63):
        d -= 1 << 64
    return -0x100000 <= d < 0x100000


def resolve_elf_sym(syms, sname, addend):
    if sname == ".text.boot":
        return syms["_start"] + addend
    if sname not in syms:
        raise RuntimeError(f"Missing ELF symbol for relocation: {sname}")
    return syms[sname] + addend


def apply_relocs_relaxed(words, base_va, relocs, syms):
    out = list(words)
    i = 0
    while i < len(relocs):
        off1, t1, s1, a1 = relocs[i]
        sym1 = resolve_elf_sym(syms, s1, a1)
        if i + 1 < len(relocs):
            off2, t2, s2, a2 = relocs[i + 1]
            pc2 = base_va + off2
            if t1 == 275 and t2 == 277 and off2 == off1 + 4 and s1 == s2 and a1 == a2 and in_adr_range(pc2, sym1):
                idx = divmod(off1, 4)[0]
                w1 = out[idx]
                w2 = out[idx + 1]
                is_adrp = (w1 & 0x9F000000) == 0x90000000
                is_add = (w2 & 0xFF800000) == 0x91000000
                rd = w1 & 0x1F
                rn = (w2 >> 5) & 0x1F
                if is_adrp and is_add and rd == rn:
                    out[idx] = 0xD503201F
                    out[idx + 1] = apply_adr(rd, pc2, sym1)
                    i += 2
                    continue
        idx = divmod(off1, 4)[0]
        pc1 = base_va + off1
        if t1 == 275:
            out[idx] = apply_adrp(out[idx], pc1, sym1)
        elif t1 == 277:
            out[idx] = apply_add_lo12(out[idx], sym1)
        elif t1 == 283:
            out[idx] = apply_call26(out[idx], pc1, sym1)
        else:
            raise RuntimeError(f"Unexpected instruction relocation kind {t1}")
        i += 1
    return out


def apply_relocs_unrelaxed(words, base_va, relocs, syms):
    out = list(words)
    for off, rtype, sname, addend in relocs:
        idx = divmod(off, 4)[0]
        pc = base_va + off
        sym_val = resolve_elf_sym(syms, sname, addend)
        if rtype == 275:
            out[idx] = apply_adrp(out[idx], pc, sym_val)
        elif rtype == 277:
            out[idx] = apply_add_lo12(out[idx], sym_val)
        elif rtype == 283:
            out[idx] = apply_call26(out[idx], pc, sym_val)
        else:
            raise RuntimeError(f"Unexpected instruction relocation kind {rtype}")
    return out


def main():
    parser = argparse.ArgumentParser(description="Verify BootAsmProofs.lean against freshly assembled boot objects and linked ELF")
    oracle_grp = parser.add_mutually_exclusive_group()
    oracle_grp.add_argument("--require-lean-oracle", action="store_true")
    oracle_grp.add_argument("--no-lean-oracle", action="store_true")
    args = parser.parse_args()

    clang = find_tool("CLANG", ["clang"])
    lld = find_tool("LLD", ["ld.lld"])

    with open(LEAN_FILE, "r", encoding="utf-8") as f:
        lean_text = f.read()

    pub_thm_count = check_lean_hygiene(lean_text)
    print(f"[LEAN] Hygiene OK, public theorems={pub_thm_count}")

    lean_boot_words = []
    for ci in range(18):
        lean_boot_words.extend(parse_lean_word_def(lean_text, f"bootTmplChunk_{ci}"))
    lean_vec_words = []
    for si in range(16):
        lean_vec_words.extend(parse_lean_word_def(lean_text, f"vecSlotTmpl_{si}"))
    for ci in range(4):
        lean_vec_words.extend(parse_lean_word_def(lean_text, f"vecCommonTmpl_{ci}"))

    lean_boot_relocs = parse_lean_reloc_def(lean_text, "bootRelocs")
    lean_boot_lit_relocs = parse_lean_reloc_def(lean_text, "bootLitPoolRelocs")
    lean_vec_relocs = parse_lean_reloc_def(lean_text, "vectorRelocs")

    if len(lean_boot_words) != 286:
        raise RuntimeError(f"Expected 286 Lean boot template words, got {len(lean_boot_words)}")
    if len(lean_vec_words) != 562:
        raise RuntimeError(f"Expected 562 Lean vector template words, got {len(lean_vec_words)}")
    if len(lean_boot_relocs) != 35:
        raise RuntimeError(f"Expected 35 Lean boot relocs, got {len(lean_boot_relocs)}")
    if len(lean_boot_lit_relocs) != 7:
        raise RuntimeError(f"Expected 7 Lean boot literal-pool relocs, got {len(lean_boot_lit_relocs)}")
    if len(lean_vec_relocs) != 1:
        raise RuntimeError(f"Expected 1 Lean vector reloc, got {len(lean_vec_relocs)}")

    with tempfile.TemporaryDirectory(prefix="brace_boot_lean_") as tmpdir:
        objs = []
        for obj_name, src_name in [("boot.o", "boot.S"), ("vectors.o", "vectors.S"), ("selftest.o", "selftest.S")]:
            obj_path = os.path.join(tmpdir, obj_name)
            objs.append(obj_path)
            run_cmd([clang, "--target=aarch64-unknown-none-elf", "-ffreestanding", "-c", os.path.join(BOOT_DIR, src_name), "-o", obj_path])
        elf_path = os.path.join(tmpdir, "brace_boot.elf")
        run_cmd([lld, "-z", "max-page-size=4096", "-T", LINKER_SCRIPT, "-o", elf_path] + objs)

        boot_raw, boot_relas = parse_obj_sec_and_relas(objs[0], ".text.boot")
        vec_raw, vec_relas = parse_obj_sec_and_relas(objs[1], ".vectors")

        if len(boot_raw) != 286 * 4 + 7 * 8:
            raise RuntimeError(f"Unexpected boot.o .text.boot size: {len(boot_raw)}")
        if len(vec_raw) != 562 * 4:
            raise RuntimeError(f"Unexpected vectors.o .vectors size: {len(vec_raw)}")

        elf_boot_tmpl = list(struct.unpack("<286I", boot_raw[:286 * 4]))
        elf_vec_tmpl = list(struct.unpack("<562I", vec_raw))

        if elf_boot_tmpl != lean_boot_words:
            for idx, (a, b) in enumerate(zip(elf_boot_tmpl, lean_boot_words)):
                if a != b:
                    raise RuntimeError(f"boot.o template mismatch at word {idx} (0x{idx*4:03x}): obj=0x{a:08x} lean=0x{b:08x}")
        if elf_vec_tmpl != lean_vec_words:
            for idx, (a, b) in enumerate(zip(elf_vec_tmpl, lean_vec_words)):
                if a != b:
                    raise RuntimeError(f"vectors.o template mismatch at word {idx} (0x{idx*4:03x}): obj=0x{a:08x} lean=0x{b:08x}")

        boot_inst_relas = [r for r in boot_relas if r[1] != 257]
        boot_lit_relas = [r for r in boot_relas if r[1] == 257]
        if boot_inst_relas != lean_boot_relocs:
            raise RuntimeError(f"boot.o instruction reloc mismatch:\nobj ={boot_inst_relas}\nlean={lean_boot_relocs}")
        if boot_lit_relas != lean_boot_lit_relocs:
            raise RuntimeError(f"boot.o literal-pool reloc mismatch:\nobj ={boot_lit_relas}\nlean={lean_boot_lit_relocs}")
        if vec_relas != lean_vec_relocs:
            raise RuntimeError(f"vectors.o reloc mismatch:\nobj ={vec_relas}\nlean={lean_vec_relocs}")
        print("[OBJ] Unlinked templates (286+562 words) and relocations (35+7+1) match 100%")

        syms, e_entry, taddr, tdata = parse_elf_syms_and_text(elf_path)
        if e_entry != syms["_start"] or syms["_start"] != taddr:
            raise RuntimeError(f"Entry/text mismatch: e_entry=0x{e_entry:x} _start=0x{syms['_start']:x} taddr=0x{taddr:x}")
        vbase = syms["__vectors_base"]
        if vbase % 2048 != 0:
            raise RuntimeError(f"__vectors_base not 2048-byte aligned: 0x{vbase:x}")
        voff = vbase - taddr
        if voff < 0 or voff % 4 != 0 or voff + 562 * 4 > len(tdata):
            raise RuntimeError(f"Invalid __vectors_base offset in .text: voff={voff}")

        lean_layout = parse_lean_boot_layout(lean_text)
        for lean_k, elf_sym in SYM_LEAN_TO_ELF.items():
            exp_addr = taddr if elf_sym == ".text.boot" else syms[elf_sym]
            if lean_layout[lean_k] != exp_addr:
                raise RuntimeError(
                    f"selftestBootLayout.{lean_k} mismatch: lean=0x{lean_layout[lean_k]:016x} elf({elf_sym})=0x{exp_addr:016x}"
                )
        print(f"[LAYOUT] All {len(lean_layout)} selftestBootLayout fields match ELF symbol table")

        expected_boot_linked = apply_relocs_relaxed(lean_boot_words, syms["_start"], lean_boot_relocs, syms)
        actual_boot_linked = list(struct.unpack("<286I", tdata[:286 * 4]))
        if expected_boot_linked != actual_boot_linked:
            for idx, (a, b) in enumerate(zip(expected_boot_linked, actual_boot_linked)):
                if a != b:
                    raise RuntimeError(f"Linked boot mismatch at word {idx} (0x{idx*4:03x}): expected=0x{a:08x} elf=0x{b:08x}")

        lean_boot_linked = []
        for ci in range(18):
            lean_boot_linked.extend(parse_lean_word_def(lean_text, f"bootLinkedChunk_{ci}"))
        if lean_boot_linked != actual_boot_linked:
            for idx, (a, b) in enumerate(zip(lean_boot_linked, actual_boot_linked)):
                if a != b:
                    raise RuntimeError(f"bootLinkedChunk mismatch at word {idx}: lean=0x{a:08x} elf=0x{b:08x}")
            raise RuntimeError(f"bootLinkedChunk length mismatch: lean={len(lean_boot_linked)} elf={len(actual_boot_linked)}")

        for off, rtype, sname, addend in lean_boot_lit_relocs:
            exp_val = resolve_elf_sym(syms, sname, addend)
            got_val = struct.unpack_from("<Q", tdata, off)[0]
            if exp_val != got_val:
                raise RuntimeError(f"Literal pool mismatch at 0x{off:03x} ({sname}+0x{addend:x}): expected=0x{exp_val:016x} elf=0x{got_val:016x}")

        expected_vec_linked = apply_relocs_unrelaxed(lean_vec_words, vbase, lean_vec_relocs, syms)
        actual_vec_linked = list(struct.unpack("<562I", tdata[voff:voff + 562 * 4]))
        if expected_vec_linked != actual_vec_linked:
            for idx, (a, b) in enumerate(zip(expected_vec_linked, actual_vec_linked)):
                if a != b:
                    raise RuntimeError(f"Linked vectors mismatch at word {idx} (0x{idx*4:03x}): expected=0x{a:08x} elf=0x{b:08x}")

        lean_vec_common_linked = []
        for ci in range(4):
            lean_vec_common_linked.extend(parse_lean_word_def(lean_text, f"vecCommonLinked_{ci}"))
        if lean_vec_common_linked != actual_vec_linked[512:]:
            raise RuntimeError("vecCommonLinked_0..3 mismatch against linked ELF .vectors common handler")
        print("[ELF] Linked .text.boot (286 words + 7 litpool entries), .vectors (562 words), and Lean linked chunks match byte-for-byte")

        run_oracle = False
        lake = None
        if args.require_lean_oracle:
            lake = find_tool("LAKE", ["lake"])
            run_oracle = True
        elif not args.no_lean_oracle:
            try:
                lake = find_tool("LAKE", ["lake"])
                run_oracle = True
            except RuntimeError:
                run_oracle = False

        if run_oracle:
            run_cmd([lake, "--dir", FORMAL_DIR, "build", "BraceKernel.BootAsmProofs", "Axioms"])
            print("[LEAN] lake build BraceKernel.BootAsmProofs Axioms OK")
            hex_words = [f"0x{w:08x}" for w in actual_boot_linked + actual_vec_linked]
            res = run_cmd([lake, "--dir", FORMAL_DIR, "exe", "arm64oracle", "roundtrip"] + hex_words)
            lines = res.stdout.splitlines()
            mismatches = [ln for ln in lines if "MATCH " not in ln]
            if len(lines) != 848 or mismatches:
                raise RuntimeError(f"arm64oracle roundtrip failed: lines={len(lines)} mismatches={mismatches[:10]}")
            fp_hits = [ln for ln in lines if "simdFp:" in ln]
            if fp_hits:
                raise RuntimeError(f"arm64oracle found forbidden simdFp instructions: {fp_hits[:5]}")
            print("[ORACLE] arm64oracle roundtrip 848/848 MATCH (0 mismatches, 0 simdFp)")
        else:
            print("[ORACLE] skipped")

    print("[PASS] BootAsmProofs.lean matches freshly assembled boot.o, vectors.o, and brace_boot.elf.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
