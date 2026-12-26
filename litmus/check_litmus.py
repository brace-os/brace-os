from collections import deque
import os
import re
import sys


LITMUS_DIR = os.path.dirname(os.path.abspath(__file__))

EXPECTED_FILES = [
    "01_spsc_ring_stlr_ldar.litmus",
    "02_cons_armed_lost_wakeup.litmus",
    "03_noncoherent_dma_head_after_stlr.litmus",
    "04_icache_elf_load_sync.litmus",
    "05_bbm_tlbi_dsb_isb.litmus",
    "06_gicv3_icenabler_rwp_eoir.litmus",
    "07_smmuv3_atc_inv_before_sync.litmus",
    "08_sgi_dsb_sy_ordering.litmus",
    "09_mcs_lock_handoff_stlr_ldar.litmus",
    "10_rmode_asid_rollover_tlbi_ipi.litmus",
    "11_percpu_slab_mpsc_remote_free.litmus",
    "12_lazy_fp_owner_cross_core_migrate.litmus",
]

ALLOWED_MNEMONICS = {
    "MOV",
    "STR",
    "STLR",
    "LDR",
    "LDAR",
    "LDAPR",
    "DMB",
    "DSB",
    "ISB",
    "DC",
    "IC",
    "TLBI",
    "IFETCH",
    "LSR",
    "AND",
    "CMP",
    "CBNZ",
    "B.NE",
    "MSR",
    "MRS",
}


def bfs_explore(initial_state, step_fn, is_forbidden, find_first_bad=True):
    visited = {initial_state}
    parent = {initial_state: (None, "init")}
    queue = deque([initial_state])
    transitions = 0
    bad_state = None
    bad_count = 0

    while queue:
        state = queue.popleft()
        if is_forbidden(state):
            bad_count += 1
            if bad_state is None:
                bad_state = state
                if find_first_bad:
                    break
        for action, nxt in step_fn(state):
            transitions += 1
            if nxt not in visited:
                visited.add(nxt)
                parent[nxt] = (state, action)
                queue.append(nxt)

    trace = []
    if bad_state is not None:
        cur = bad_state
        while cur is not None:
            prev, action = parent[cur]
            trace.append((action, cur))
            cur = prev
        trace.reverse()

    return {
        "states": len(visited),
        "transitions": transitions,
        "bad_count": bad_count,
        "bad_state": bad_state,
        "trace": trace,
    }


def _parse_int_lit(tok):
    s = tok.lstrip(chr(35)).strip()
    if s.startswith("0x") or s.startswith("0X"):
        return int(s, 16)
    return int(s, 10)


def _parse_insn(text):
    s = text.strip()
    if not s:
        return None
    label = None
    m_lbl = re.fullmatch(r"([A-Za-z_]\w*):", s)
    if m_lbl:
        return ("LABEL", m_lbl.group(1), ())
    parts = s.split(None, 1)
    op = parts[0].upper()
    if op not in ALLOWED_MNEMONICS:
        raise ValueError(f"unknown mnemonic '{op}' in '{s}'")
    rest = parts[1].strip() if len(parts) > 1 else ""
    if op in ("DMB", "DSB"):
        if not re.fullmatch(r"(ISH|ISHST|ISHLD|OSH|OSHST|OSHLD|SY)", rest.upper()):
            raise ValueError(f"invalid barrier domain '{rest}' in '{s}'")
        return (op, rest.upper(), ())
    if op == "ISB":
        if rest:
            raise ValueError(f"unexpected operand for ISB: '{rest}'")
        return ("ISB", "", ())
    if op in ("DC", "IC", "TLBI"):
        sub_parts = [p.strip() for p in rest.split(",")]
        if len(sub_parts) != 2 or not re.fullmatch(r"[A-Za-z0-9_]+", sub_parts[0]) or not re.fullmatch(r"(?:[WX]\d+|XZR|WZR)", sub_parts[1].upper()):
            raise ValueError(f"invalid maintenance instruction '{s}'")
        return (op, sub_parts[0].upper(), (sub_parts[1].upper(),))
    if op == "MOV":
        ops = [p.strip() for p in rest.split(",")]
        if len(ops) != 2 or not re.fullmatch(r"[WX]\d+", ops[0].upper()) or not re.fullmatch(r".+", ops[1]):
            raise ValueError(f"invalid MOV '{s}'")
        return ("MOV", ops[0].upper(), (ops[1],))
    if op in ("STR", "STLR", "LDR", "LDAR", "LDAPR", "IFETCH"):
        m = re.fullmatch(r"([WX]\d+)\s*,\s*\[([WX]\d+)\]", rest.upper())
        if not m:
            raise ValueError(f"invalid memory op '{s}'")
        return (op, m.group(1), (m.group(2),))
    if op in ("LSR", "AND"):
        ops = [p.strip() for p in rest.split(",")]
        if len(ops) != 3 or not re.fullmatch(r"[WX]\d+", ops[0].upper()) or not re.fullmatch(r"[WX]\d+", ops[1].upper()):
            raise ValueError(f"invalid ALU op '{s}'")
        return (op, ops[0].upper(), (ops[1].upper(), ops[2]))
    if op == "CMP":
        ops = [p.strip() for p in rest.split(",")]
        if len(ops) != 2 or not re.fullmatch(r"[WX]\d+", ops[0].upper()):
            raise ValueError(f"invalid CMP '{s}'")
        return ("CMP", ops[0].upper(), (ops[1],))
    if op == "CBNZ":
        ops = [p.strip() for p in rest.split(",")]
        if len(ops) != 2 or not re.fullmatch(r"[WX]\d+", ops[0].upper()) or not re.fullmatch(r"[A-Za-z_]\w*", ops[1]):
            raise ValueError(f"invalid CBNZ '{s}'")
        return ("CBNZ", ops[0].upper(), (ops[1],))
    if op == "B.NE":
        if not re.fullmatch(r"[A-Za-z_]\w*", rest):
            raise ValueError(f"invalid B.NE '{s}'")
        return ("B.NE", rest, ())
    if op == "MSR":
        ops = [p.strip() for p in rest.split(",")]
        if len(ops) != 2 or not re.fullmatch(r"[A-Za-z0-9_]+", ops[0]) or not re.fullmatch(r"[WX]\d+", ops[1].upper()):
            raise ValueError(f"invalid MSR '{s}'")
        return ("MSR", ops[0].upper(), (ops[1].upper(),))
    if op == "MRS":
        ops = [p.strip() for p in rest.split(",")]
        if len(ops) != 2 or not re.fullmatch(r"[WX]\d+", ops[0].upper()) or not re.fullmatch(r"[A-Za-z0-9_]+", ops[1]):
            raise ValueError(f"invalid MRS '{s}'")
        return ("MRS", ops[0].upper(), (ops[1].upper(),))
    return (label, op, ())


def parse_litmus_text(raw, expected_stem):
    errors = []
    hash_ch = chr(35)
    slash_slash = chr(47) * 2
    slash_star = chr(47) + chr(42)
    star_slash = chr(42) + chr(47)
    paren_star = chr(40) + chr(42)
    star_paren = chr(42) + chr(41)
    dash_dash = chr(45) * 2
    slash_dash = chr(47) + chr(45)

    for tok_name, tok in [
        ("line comment", slash_slash),
        ("block comment start", slash_star),
        ("block comment end", star_slash),
        ("ml comment start", paren_star),
        ("ml comment end", star_paren),
        ("dash comment", dash_dash),
        ("lean comment", slash_dash),
    ]:
        if tok in raw:
            errors.append(f"forbidden {tok_name} in {expected_stem}")

    lines = [ln.rstrip("\r") for ln in raw.split("\n")]
    while lines and lines[-1] == "":
        lines.pop()

    for idx, ln in enumerate(lines, start=1):
        if ln.lstrip().startswith(hash_ch):
            errors.append(f"line {idx}: comment line in {expected_stem}")

    if not lines:
        return None, [f"empty file {expected_stem}"]

    expected_header = f"AArch64 {expected_stem}"
    if lines[0].strip() != expected_header:
        errors.append(f"bad header '{lines[0]}', expected '{expected_header}'")

    if len(lines) < 5 or lines[1].strip() != "{":
        errors.append("missing init block opening brace")
        return None, errors

    close_idx = None
    for i in range(2, len(lines)):
        if lines[i].strip() == "}":
            close_idx = i
            break
    if close_idx is None:
        errors.append("missing init block closing brace")
        return None, errors

    regs = {0: {}, 1: {}}
    init_vals = {}
    for i in range(2, close_idx):
        entry = lines[i].strip()
        if not entry:
            continue
        if not entry.endswith(";"):
            errors.append(f"line {i + 1}: init line missing semicolon")
            continue
        for stmt in entry.split(";"):
            st = stmt.strip()
            if not st:
                continue
            m_reg = re.fullmatch(r"([01]):([WX]\d+)=([A-Za-z_]\w*)", st)
            m_val = re.fullmatch(r"([A-Za-z_]\w*)=(0x[0-9A-Fa-f]+|\d+)", st)
            if m_reg:
                regs[int(m_reg.group(1))][m_reg.group(2).upper()] = m_reg.group(3)
            elif m_val:
                init_vals[m_val.group(1)] = _parse_int_lit(m_val.group(2))
            else:
                errors.append(f"line {i + 1}: invalid init statement '{st}'")

    proc_header_idx = close_idx + 1
    if proc_header_idx >= len(lines):
        errors.append("missing process header row")
        return None, errors

    hdr = lines[proc_header_idx].strip()
    if not hdr.endswith(";"):
        errors.append("process header missing semicolon")
    hdr_cols = [c.strip() for c in hdr.rstrip(";").split("|")]
    if hdr_cols != ["P0", "P1"]:
        errors.append(f"expected P0 | P1 header, got {hdr_cols}")

    procs = {0: [], 1: []}
    exists_idx = None
    for i in range(proc_header_idx + 1, len(lines)):
        s = lines[i].strip()
        if s.startswith("exists"):
            exists_idx = i
            break
        if not s.endswith(";"):
            errors.append(f"line {i + 1}: instruction row missing semicolon")
        cols = s.rstrip(";").split("|")
        if len(cols) != 2:
            errors.append(f"line {i + 1}: column count mismatch ({len(cols)} vs 2)")
            continue
        for pid in (0, 1):
            cell = cols[pid].strip()
            if cell:
                try:
                    insn = _parse_insn(cell)
                    if insn is not None:
                        procs[pid].append(insn)
                except ValueError as exc:
                    errors.append(f"line {i + 1} P{pid}: {exc}")

    if exists_idx is None:
        errors.append("missing exists clause")
        return None, errors

    exists_line = " ".join(lines[exists_idx:]).strip()
    m = re.fullmatch(r"exists\s*\((.+)\)", exists_line)
    exists_body = None
    if not m:
        errors.append(f"malformed exists clause: {exists_line}")
    else:
        exists_body = m.group(1).strip()
        depth = 0
        for ch in exists_body:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    errors.append("unbalanced parenthesis in exists clause")
                    break
        if depth != 0:
            errors.append("unbalanced parenthesis in exists clause")
        if not re.search(r"[01]:[WX]\d+=\d+", exists_body):
            errors.append("exists clause has no register predicate atoms")

    if errors:
        return None, errors

    return {
        "stem": expected_stem,
        "regs": regs,
        "init_vals": init_vals,
        "procs": procs,
        "exists": exists_body,
    }, []


def parse_litmus_file(path):
    name = os.path.basename(path)
    stem = os.path.splitext(name)[0]
    with open(path, "r", encoding="utf-8") as fh:
        raw = fh.read()
    return parse_litmus_text(raw, stem)


def _sym_for(ast, pid, reg):
    key = "X" + reg[1:]
    if key in ast["regs"][pid]:
        return ast["regs"][pid][key]
    if reg in ast["regs"][pid]:
        return ast["regs"][pid][reg]
    return None


def _norm_reg(reg):
    r = reg.upper()
    if r.startswith("W") and r[1:].isdigit():
        return "X" + r[1:]
    return r


def _track_imm_map(insns):
    vals = {}
    out = []
    for op, a, b in insns:
        if op == "MOV":
            vals[_norm_reg(a)] = _parse_int_lit(b[0])
        if op == "MSR" and b:
            imm = vals.get(_norm_reg(b[0]))
        else:
            imm = vals.get(_norm_reg(a))
        out.append((op, a, b, imm))
    return out


def derive_01_args(ast):
    if ast["exists"] != "1:X0=1 /\\ 1:X2=0":
        raise ValueError(f"01 unexpected exists: {ast['exists']}")
    p0_bar = "none"
    use_stlr = False
    seen_desc = False
    for op, a, b, _ in _track_imm_map(ast["procs"][0]):
        if op in ("STR", "STLR"):
            sym = _sym_for(ast, 0, b[0])
            if sym == "desc":
                seen_desc = True
            elif sym == "head" and seen_desc:
                use_stlr = (op == "STLR")
        elif op == "DMB" and seen_desc:
            p0_bar = "dmb_" + a.lower()
    use_ldar = False
    dmb_ishld = False
    seen_head = False
    for op, a, b, _ in _track_imm_map(ast["procs"][1]):
        if op in ("LDR", "LDAR"):
            sym = _sym_for(ast, 1, b[0])
            if sym == "head":
                seen_head = True
                use_ldar = (op == "LDAR")
        elif op == "DMB" and a == "ISHLD" and seen_head:
            dmb_ishld = True
    return dict(p0_bar=p0_bar, use_stlr=use_stlr, use_ldar=use_ldar, dmb_ishld=dmb_ishld)


def derive_02_args(ast):
    if ast["exists"] != "0:X2=0 /\\ 1:X2=0":
        raise ValueError(f"02 unexpected exists: {ast['exists']}")
    out = {}
    for pid, prefix in ((0, "p0"), (1, "p1")):
        rel = False
        bar = "none"
        acq = "ldr"
        for op, a, b, _ in _track_imm_map(ast["procs"][pid]):
            if op in ("STR", "STLR"):
                rel = (op == "STLR")
            elif op == "DMB":
                bar = "dmb_" + a.lower()
            elif op in ("LDR", "LDAR", "LDAPR"):
                acq = op.lower()
        out[f"{prefix}_rel"] = rel
        out[f"{prefix}_bar"] = bar
        out[f"{prefix}_acq"] = acq
    return out


def derive_03_args(ast):
    if ast["exists"] != "(1:X0=1 /\\ 1:X2=0) \\/ (1:X5=1 /\\ 1:X0=0)":
        raise ValueError(f"03 unexpected exists: {ast['exists']}")
    cvac_desc = False
    bar_mid = "none"
    bar_end = "none"
    cvac_head_pos = None
    stlr_head_pos = None
    pos = 0
    for op, a, b, _ in _track_imm_map(ast["procs"][0]):
        if op == "DC" and a == "CVAC":
            sym = _sym_for(ast, 0, b[0])
            if sym == "desc":
                cvac_desc = True
            elif sym == "head":
                cvac_head_pos = pos
        elif op in ("STR", "STLR"):
            sym = _sym_for(ast, 0, b[0])
            if sym == "head":
                stlr_head_pos = pos
        elif op in ("DSB", "DMB"):
            bname = f"{op.lower()}_{a.lower()}"
            if stlr_head_pos is None:
                bar_mid = bname
            else:
                bar_end = bname
        pos += 1
    if cvac_head_pos is None:
        cvac_head_mode = "none"
    elif stlr_head_pos is not None and cvac_head_pos < stlr_head_pos:
        cvac_head_mode = "before"
    else:
        cvac_head_mode = "after"
    return dict(cvac_desc=cvac_desc, bar_mid=bar_mid, cvac_head_mode=cvac_head_mode, bar_end=bar_end)


def derive_04_args(ast):
    if ast["exists"] != "0:X2=0 \\/ (1:X0=1 /\\ 1:X2=0)":
        raise ValueError(f"04 unexpected exists: {ast['exists']}")
    dc_cvau = False
    dsb_after_cvau = False
    ic_ivau = False
    dsb_after_ivau = False
    isb_p0 = False
    for op, a, b, _ in _track_imm_map(ast["procs"][0]):
        if op == "DC" and a == "CVAU":
            dc_cvau = True
        elif op == "DSB" and a == "ISH":
            if dc_cvau and not ic_ivau:
                dsb_after_cvau = True
            elif ic_ivau:
                dsb_after_ivau = True
        elif op == "IC" and a == "IVAU":
            ic_ivau = True
        elif op == "ISB":
            isb_p0 = True
    isb_p1 = any(op == "ISB" for op, _, _ in ast["procs"][1])
    return dict(
        dc_cvau=dc_cvau,
        dsb_after_cvau=dsb_after_cvau,
        ic_ivau=ic_ivau,
        dsb_after_ivau=dsb_after_ivau,
        isb_p0=isb_p0,
        isb_p1=isb_p1,
    )


def derive_05_args(ast):
    if ast["exists"] != "0:X7=1 \\/ (1:X0=1 /\\ 1:X2=1)":
        raise ValueError(f"05 unexpected exists: {ast['exists']}")
    do_break = False
    dsb_ishst = False
    do_tlbi = False
    dsb_ish = False
    isb_p0 = False
    has_shift = False
    for op, a, b, imm in _track_imm_map(ast["procs"][0]):
        if op == "STR" and _sym_for(ast, 0, b[0]) == "pte" and imm == 0:
            do_break = True
        elif op == "DSB" and a == "ISHST":
            dsb_ishst = True
        elif op == "LSR" and _parse_int_lit(b[1]) == 12:
            has_shift = True
        elif op == "TLBI" and a == "VAE1IS":
            do_tlbi = True
        elif op == "DSB" and a == "ISH":
            dsb_ish = True
        elif op == "ISB":
            isb_p0 = True
    if not has_shift:
        raise ValueError("05 missing LSR #12 before TLBI VAE1IS")
    isb_p1 = any(op == "ISB" for op, _, _ in ast["procs"][1])
    return dict(do_break=do_break, dsb_ishst=dsb_ishst, do_tlbi=do_tlbi, dsb_ish=dsb_ish, isb_p0=isb_p0, isb_p1=isb_p1)


def derive_06_args(ast):
    if ast["exists"] != "1:X5=33 /\\ 1:X0=1":
        raise ValueError(f"06 unexpected exists: {ast['exists']}")
    write_icenabler = False
    icenabler_val = 0
    bar = "none"
    poll_rwp = False
    rwp_mask_bit31 = False
    for op, a, b, imm in _track_imm_map(ast["procs"][0]):
        if op in ("STR", "STLR") and _sym_for(ast, 0, b[0]) == "gicd_icenabler1":
            write_icenabler = True
            icenabler_val = imm if imm is not None else 0
        elif op in ("DSB", "DMB"):
            bar = f"{op.lower()}_{a.lower()}"
        elif op == "AND" and _parse_int_lit(b[1]) == 0x80000000:
            rwp_mask_bit31 = True
        elif op == "CBNZ":
            poll_rwp = True
    return dict(
        write_icenabler=write_icenabler,
        icenabler_val=icenabler_val,
        bar=bar,
        poll_rwp=poll_rwp,
        rwp_mask_bit31=rwp_mask_bit31,
    )


def derive_07_args(ast):
    if ast["exists"] != "1:X5=2 /\\ 1:X4=1":
        raise ValueError(f"07 unexpected exists: {ast['exists']}")
    clear_ste = False
    dsb_oshst = False
    cmd_cfgi = False
    cmd_atc_inv = False
    sync_after_cfgi = False
    enq_sync = False
    wait_sync = False
    ring_doorbell = False
    cfgi_pos = None
    atc_pos = None
    sync_positions = []
    pos = 0
    for op, a, b, imm in _track_imm_map(ast["procs"][0]):
        if op in ("STR", "STLR"):
            sym = _sym_for(ast, 0, b[0])
            if sym == "ste_v" and imm == 0:
                clear_ste = True
            elif sym == "cmdq_cfgi":
                cmd_cfgi = True
                cfgi_pos = pos
            elif sym == "cmdq_atc":
                cmd_atc_inv = True
                atc_pos = pos
            elif sym == "cmdq_sync":
                sync_positions.append(pos)
            elif sym == "cmdq_prod":
                ring_doorbell = True
        elif op == "DSB" and a == "OSHST" and not cmd_cfgi:
            dsb_oshst = True
        elif op == "B.NE":
            wait_sync = True
        pos += 1
    if cfgi_pos is not None and atc_pos is not None:
        sync_after_cfgi = any(cfgi_pos < sp < atc_pos for sp in sync_positions)
    if atc_pos is not None:
        enq_sync = any(sp > atc_pos for sp in sync_positions)
    sync_before_atc = (not enq_sync) and sync_after_cfgi
    return dict(
        clear_ste=clear_ste,
        dsb_oshst=dsb_oshst,
        cmd_cfgi=cmd_cfgi,
        sync_after_cfgi=sync_after_cfgi,
        cmd_atc_inv=cmd_atc_inv,
        enq_sync=enq_sync,
        wait_sync=wait_sync,
        ring_doorbell=ring_doorbell,
        sync_before_atc=sync_before_atc,
    )


def derive_08_args(ast):
    if ast["exists"] != "1:X0=1 /\\ 1:X2=0":
        raise ValueError(f"08 unexpected exists: {ast['exists']}")
    barrier = "none"
    sgi_val = 0
    seen_msg = False
    for op, a, b, imm in _track_imm_map(ast["procs"][0]):
        if op in ("STR", "STLR") and _sym_for(ast, 0, b[0]) == "msg":
            seen_msg = True
        elif op in ("DSB", "DMB") and seen_msg:
            barrier = f"{op.lower()}_{a.lower()}"
        elif op == "MSR" and a == "ICC_SGI1R_EL1":
            sgi_val = imm if imm is not None else 0
    p1_iar = False
    p1_isb = False
    seen_msg_ld = False
    for op, a, b in ast["procs"][1]:
        if op == "MRS" and b and b[0] == "ICC_IAR1_EL1" and not seen_msg_ld:
            p1_iar = True
        elif op == "ISB" and not seen_msg_ld:
            p1_isb = True
        elif op in ("LDR", "LDAR") and _sym_for(ast, 1, b[0]) == "msg":
            seen_msg_ld = True
    return dict(barrier=barrier, sgi_val=sgi_val, p1_iar=p1_iar, p1_isb=p1_isb)


def derive_09_args(ast):
    if ast["exists"] != "1:X0=0 /\\ 1:X2=0":
        raise ValueError(f"09 unexpected exists: {ast['exists']}")
    p0_bar = "none"
    use_stlr = False
    has_rel = False
    seen_data = False
    for op, a, b, imm in _track_imm_map(ast["procs"][0]):
        if op in ("STR", "STLR"):
            sym = _sym_for(ast, 0, b[0])
            if sym == "shared_data":
                seen_data = True
            elif sym == "node_locked" and seen_data and imm == 0:
                has_rel = True
                use_stlr = (op == "STLR")
        elif op == "DMB" and seen_data and not has_rel:
            p0_bar = "dmb_" + a.lower()
    use_ldar = False
    p1_bar = "none"
    seen_lock = False
    for op, a, b, _ in _track_imm_map(ast["procs"][1]):
        if op in ("LDR", "LDAR", "LDAPR"):
            sym = _sym_for(ast, 1, b[0])
            if sym == "node_locked":
                seen_lock = True
                use_ldar = (op == "LDAR")
        elif op == "DMB" and seen_lock:
            p1_bar = "dmb_" + a.lower()
    return dict(p0_bar=p0_bar, use_stlr=use_stlr, use_ldar=use_ldar, p1_bar=p1_bar, has_rel=has_rel)


def derive_10_args(ast):
    if ast["exists"] != "1:X0=1 /\\ 1:X2=1":
        raise ValueError(f"10 unexpected exists: {ast['exists']}")
    do_pte_str = False
    pre_bar = "none"
    post_bar = "none"
    do_tlbi = False
    asid_val = 0
    sgi_val = 0
    for op, a, b, imm in _track_imm_map(ast["procs"][0]):
        if op in ("STR", "STLR") and _sym_for(ast, 0, b[0]) == "pte":
            do_pte_str = True
        elif op in ("DSB", "DMB"):
            bname = f"{op.lower()}_{a.lower()}"
            if not do_tlbi:
                if bname in ("dsb_ish", "dsb_sy", "dmb_ish"):
                    post_bar = bname
                else:
                    pre_bar = bname
            else:
                post_bar = bname
        elif op == "TLBI" and a == "VMALLE1IS":
            do_tlbi = True
            asid_val = 0x0001000000000000
        elif op == "TLBI" and a == "ASIDE1IS":
            do_tlbi = True
            sym = _sym_for(ast, 0, b[0])
            if sym and sym in ast["init_vals"]:
                asid_val = ast["init_vals"][sym]
        elif op == "MSR" and a == "ICC_SGI1R_EL1":
            sgi_val = imm if imm is not None else 0
    p1_iar = False
    p1_isb = False
    seen_va_ld = False
    for op, a, b in ast["procs"][1]:
        if op == "MRS" and b and b[0] == "ICC_IAR1_EL1" and not seen_va_ld:
            p1_iar = True
        elif op == "ISB" and not seen_va_ld:
            p1_isb = True
        elif op in ("LDR", "LDAR") and _sym_for(ast, 1, b[0]) == "va":
            seen_va_ld = True
    return dict(
        pre_bar=pre_bar,
        do_tlbi=do_tlbi,
        asid_val=asid_val,
        post_bar=post_bar,
        sgi_val=sgi_val,
        p1_iar=p1_iar,
        p1_isb=p1_isb,
        do_pte_str=do_pte_str,
    )


def derive_11_args(ast):
    if ast["exists"] != "0:X0=1 /\\ 0:X2=0":
        raise ValueError(f"11 unexpected exists: {ast['exists']}")
    do_scrub = False
    p1_bar = "none"
    use_stlr = False
    has_rel = False
    for op, a, b, imm in _track_imm_map(ast["procs"][1]):
        if op in ("STR", "STLR"):
            sym = _sym_for(ast, 1, b[0])
            if sym == "frame_poison":
                do_scrub = True
            elif sym == "remote_head" and do_scrub and imm == 1:
                has_rel = True
                use_stlr = (op == "STLR")
        elif op == "DMB" and do_scrub and not has_rel:
            p1_bar = "dmb_" + a.lower()
    use_ldar = False
    p0_bar = "none"
    seen_head = False
    for op, a, b, _ in _track_imm_map(ast["procs"][0]):
        if op in ("LDR", "LDAR"):
            sym = _sym_for(ast, 0, b[0])
            if sym == "remote_head":
                seen_head = True
                use_ldar = (op == "LDAR")
        elif op == "DMB" and seen_head:
            p0_bar = "dmb_" + a.lower()
    return dict(do_scrub=do_scrub, p1_bar=p1_bar, use_stlr=use_stlr, use_ldar=use_ldar, p0_bar=p0_bar, has_rel=has_rel)


def derive_12_args(ast):
    if ast["exists"] != "1:X0=1 /\\ 1:X2=0":
        raise ValueError(f"12 unexpected exists: {ast['exists']}")
    p0_bar = "none"
    use_stlr = False
    has_rel = False
    seen_bank = False
    for op, a, b, imm in _track_imm_map(ast["procs"][0]):
        if op in ("STR", "STLR"):
            sym = _sym_for(ast, 0, b[0])
            if sym == "fp_bank":
                seen_bank = True
            elif sym == "owner_migrated" and seen_bank and imm == 1:
                has_rel = True
                use_stlr = (op == "STLR")
        elif op == "DMB" and seen_bank and not has_rel:
            p0_bar = "dmb_" + a.lower()
    use_ldar = False
    p1_bar = "none"
    fpen_enable = False
    isb_after_fpen = False
    seen_mig = False
    seen_fpen = False
    seen_bank_ld = False
    for op, a, b, imm in _track_imm_map(ast["procs"][1]):
        if op in ("LDR", "LDAR"):
            sym = _sym_for(ast, 1, b[0])
            if sym == "owner_migrated":
                seen_mig = True
                use_ldar = (op == "LDAR")
            elif sym == "fp_bank":
                seen_bank_ld = True
        elif op == "DMB" and seen_mig and not seen_bank_ld:
            p1_bar = "dmb_" + a.lower()
        elif op == "MSR" and a == "CPACR_EL1" and not seen_bank_ld:
            if imm is not None and (imm & 0x00300000) == 0x00300000:
                seen_fpen = True
                fpen_enable = True
        elif op == "ISB" and seen_fpen and not seen_bank_ld:
            isb_after_fpen = True
    return dict(
        p0_bar=p0_bar,
        use_stlr=use_stlr,
        use_ldar=use_ldar,
        p1_bar=p1_bar,
        fpen_enable=fpen_enable,
        isb_after_fpen=isb_after_fpen,
        has_rel=has_rel,
    )


def check_01_mp(p0_bar="dmb_ishst", use_stlr=True, use_ldar=True, dmb_ishld=True):
    if p0_bar not in ("dmb_ishst", "dmb_ishld", "none"):
        raise ValueError(f"unknown p0_bar '{p0_bar}'")
    p0_ops = [("str", "desc", 1, False)]
    if p0_bar != "none":
        p0_ops.append((p0_bar,))
    p0_ops.append(("str", "head", 1, use_stlr))
    p0_ops = tuple(p0_ops)
    n0 = len(p0_ops)
    init = (0, 0, (), 0, 0, None, None)

    def step(s):
        mem_desc, mem_head, sb, pc0, issued1, r_head, r_desc = s
        if pc0 < n0:
            op = p0_ops[pc0]
            if op[0] == "str":
                _, addr, val, is_rel = op
                lbl = f"P0:STLR({addr}={val})" if is_rel else f"P0:STR({addr}={val})"
                yield (lbl, (mem_desc, mem_head, sb + ((addr, val, is_rel),), pc0 + 1, issued1, r_head, r_desc))
            elif op[0] == "dmb_ishst":
                if not sb:
                    yield ("P0:DMB_ISHST", (mem_desc, mem_head, sb, pc0 + 1, issued1, r_head, r_desc))
            elif op[0] == "dmb_ishld":
                yield ("P0:DMB_ISHLD", (mem_desc, mem_head, sb, pc0 + 1, issued1, r_head, r_desc))

        for idx, (addr, val, is_rel) in enumerate(sb):
            blocked = False
            for j in range(idx):
                if sb[j][2] or is_rel:
                    blocked = True
                    break
            if not blocked:
                new_sb = sb[:idx] + sb[idx + 1:]
                nd = val if addr == "desc" else mem_desc
                nh = val if addr == "head" else mem_head
                yield (f"SB:drain({addr}={val})", (nd, nh, new_sb, pc0, issued1, r_head, r_desc))

        head_idx = 0
        bar_idx = 1 if dmb_ishld else -1
        desc_idx = 2 if dmb_ishld else 1

        if not (issued1 & (1 << head_idx)):
            lbl = "P1:LDAR(head)" if use_ldar else "P1:LDR(head)"
            yield (f"{lbl}={mem_head}", (mem_desc, mem_head, sb, pc0, issued1 | (1 << head_idx), mem_head, r_desc))

        if dmb_ishld and (issued1 & (1 << head_idx)) and not (issued1 & (1 << bar_idx)):
            yield ("P1:DMB_ISHLD", (mem_desc, mem_head, sb, pc0, issued1 | (1 << bar_idx), r_head, r_desc))

        if not (issued1 & (1 << desc_idx)):
            can_issue = True
            if (use_ldar or dmb_ishld) and not (issued1 & (1 << head_idx)):
                can_issue = False
            if dmb_ishld and not (issued1 & (1 << bar_idx)):
                can_issue = False
            if can_issue:
                yield (f"P1:LDR(desc)={mem_desc}", (mem_desc, mem_head, sb, pc0, issued1 | (1 << desc_idx), r_head, mem_desc))

    def forbidden(s):
        return s[5] == 1 and s[6] == 0

    return bfs_explore(init, step, forbidden)


def check_02_sb(p0_rel=True, p0_bar="dmb_ish", p0_acq="ldar", p1_rel=True, p1_bar="dmb_ish", p1_acq="ldar"):
    valid_bars = ("dmb_ish", "dmb_ishst", "dmb_ishld", "none")
    valid_acqs = ("ldar", "ldapr", "ldr")
    if p0_bar not in valid_bars or p1_bar not in valid_bars:
        raise ValueError(f"unknown barrier '{p0_bar}'/'{p1_bar}'")
    if p0_acq not in valid_acqs or p1_acq not in valid_acqs:
        raise ValueError(f"unknown load '{p0_acq}'/'{p1_acq}'")

    init = (0, 0, (), (), 0, 0, None, None)

    def drain_sb(mem_h, mem_a, sb, tag):
        if sb:
            addr, val, _ = sb[0]
            nh = val if addr == "head" else mem_h
            na = val if addr == "armed" else mem_a
            yield (f"{tag}:drain({addr}={val})", nh, na, sb[1:])

    def step_pe(mem_h, mem_a, sb, pc, rel, bar, acq, st_addr, ld_addr, tag):
        if pc == 0:
            lbl = f"{tag}:STLR({st_addr}=1)" if rel else f"{tag}:STR({st_addr}=1)"
            yield (lbl, sb + ((st_addr, 1, rel),), 1, None)
        elif pc == 1:
            if bar == "dmb_ish":
                if not sb:
                    yield (f"{tag}:DMB_ISH", sb, 2, None)
            elif bar in ("dmb_ishst", "dmb_ishld"):
                yield (f"{tag}:{bar.upper()}", sb, 2, None)
            else:
                has_rel = any(e[2] for e in sb)
                if acq != "ldar" or not has_rel:
                    val = mem_a if ld_addr == "armed" else mem_h
                    yield (f"{tag}:{acq.upper()}({ld_addr})={val}", sb, 2, val)
        elif pc == 2 and bar != "none":
            has_rel = any(e[2] for e in sb)
            if acq != "ldar" or not has_rel:
                val = mem_a if ld_addr == "armed" else mem_h
                yield (f"{tag}:{acq.upper()}({ld_addr})={val}", sb, 3, val)

    def step(s):
        mem_h, mem_a, sb0, sb1, pc0, pc1, r0, r1 = s
        for lbl, nsb0, npc0, nr0 in step_pe(mem_h, mem_a, sb0, pc0, p0_rel, p0_bar, p0_acq, "head", "armed", "P0"):
            yield (lbl, (mem_h, mem_a, nsb0, sb1, npc0, pc1, r0 if nr0 is None else nr0, r1))
        for lbl, nsb1, npc1, nr1 in step_pe(mem_h, mem_a, sb1, pc1, p1_rel, p1_bar, p1_acq, "armed", "head", "P1"):
            yield (lbl, (mem_h, mem_a, sb0, nsb1, pc0, npc1, r0, r1 if nr1 is None else nr1))
        for lbl, nh, na, nsb in drain_sb(mem_h, mem_a, sb0, "SB0"):
            yield (lbl, (nh, na, nsb, sb1, pc0, pc1, r0, r1))
        for lbl, nh, na, nsb in drain_sb(mem_h, mem_a, sb1, "SB1"):
            yield (lbl, (nh, na, sb0, nsb, pc0, pc1, r0, r1))

    def forbidden(s):
        return s[6] == 0 and s[7] == 0

    return bfs_explore(init, step, forbidden)


def check_03_noncoherent_dma(cvac_desc=True, bar_mid="dsb_oshst", cvac_head_mode="after", bar_end="dsb_oshst"):
    valid_bars = ("dsb_oshst", "dmb_ishst", "none")
    if bar_mid not in valid_bars or bar_end not in valid_bars:
        raise ValueError(f"unknown dma barrier '{bar_mid}'/'{bar_end}'")
    if cvac_head_mode not in ("before", "after", "none"):
        raise ValueError(f"unknown cvac_head_mode '{cvac_head_mode}'")

    ops = ["str_desc"]
    if cvac_desc:
        ops.append("cvac_desc")
    if bar_mid != "none":
        ops.append(bar_mid)
    if cvac_head_mode == "before":
        ops.append("cvac_head")
        ops.append("stlr_head")
    elif cvac_head_mode == "after":
        ops.append("stlr_head")
        ops.append("cvac_head")
    else:
        ops.append("stlr_head")
    if bar_end != "none":
        ops.append(bar_end)
    ops = tuple(ops)
    n_ops = len(ops)

    init = (0, 0, 0, 0, 0, 0, (), 0, 0, 0, None, None, 0)

    def step(s):
        dram_d, dram_h, dc_d, dc_h, dirty_d, dirty_h, sb, pend_cd, pend_ch, pc0, dev_h, dev_d, cpu_done = s

        if pc0 < n_ops:
            op = ops[pc0]
            if op == "str_desc":
                yield ("P0:STR(desc=1)", (dram_d, dram_h, dc_d, dc_h, dirty_d, dirty_h, sb + (("desc", 1, False),), pend_cd, pend_ch, pc0 + 1, dev_h, dev_d, cpu_done))
            elif op == "stlr_head":
                yield ("P0:STLR(head=1)", (dram_d, dram_h, dc_d, dc_h, dirty_d, dirty_h, sb + (("head", 1, True),), pend_cd, pend_ch, pc0 + 1, dev_h, dev_d, cpu_done))
            elif op == "cvac_desc":
                if not any(a == "desc" for a, _, _ in sb):
                    yield ("P0:DC_CVAC(desc)", (dram_d, dram_h, dc_d, dc_h, dirty_d, dirty_h, sb, 1 if dirty_d else pend_cd, pend_ch, pc0 + 1, dev_h, dev_d, cpu_done))
            elif op == "cvac_head":
                if not any(a == "head" for a, _, _ in sb):
                    yield ("P0:DC_CVAC(head)", (dram_d, dram_h, dc_d, dc_h, dirty_d, dirty_h, sb, pend_cd, 1 if dirty_h else pend_ch, pc0 + 1, dev_h, dev_d, cpu_done))
            elif op == "dsb_oshst":
                if not sb and pend_cd == 0 and pend_ch == 0:
                    yield ("P0:DSB_OSHST", (dram_d, dram_h, dc_d, dc_h, dirty_d, dirty_h, sb, pend_cd, pend_ch, pc0 + 1, dev_h, dev_d, cpu_done))
            elif op == "dmb_ishst":
                yield ("P0:DMB_ISHST", (dram_d, dram_h, dc_d, dc_h, dirty_d, dirty_h, sb, pend_cd, pend_ch, pc0 + 1, dev_h, dev_d, cpu_done))
        elif cpu_done == 0:
            yield ("P0:DONE", (dram_d, dram_h, dc_d, dc_h, dirty_d, dirty_h, sb, pend_cd, pend_ch, pc0, dev_h, dev_d, 1))

        if sb:
            addr, val, _ = sb[0]
            if addr == "desc":
                yield ("SB:drain(desc->dcache)", (dram_d, dram_h, val, dc_h, 1, dirty_h, sb[1:], pend_cd, pend_ch, pc0, dev_h, dev_d, cpu_done))
            else:
                yield ("SB:drain(head->dcache)", (dram_d, dram_h, dc_d, val, dirty_d, 1, sb[1:], pend_cd, pend_ch, pc0, dev_h, dev_d, cpu_done))

        if pend_cd == 1:
            yield ("DC:clean(desc->DRAM)", (dc_d, dram_h, dc_d, dc_h, 0, dirty_h, sb, 0, pend_ch, pc0, dev_h, dev_d, cpu_done))
        if pend_ch == 1:
            yield ("DC:clean(head->DRAM)", (dram_d, dc_h, dc_d, dc_h, dirty_d, 0, sb, pend_cd, 0, pc0, dev_h, dev_d, cpu_done))

        if dirty_d == 1:
            yield ("DC:evict(desc->DRAM)", (dc_d, dram_h, dc_d, dc_h, 0, dirty_h, sb, 0, pend_ch, pc0, dev_h, dev_d, cpu_done))
        if dirty_h == 1:
            yield ("DC:evict(head->DRAM)", (dram_d, dc_h, dc_d, dc_h, dirty_d, 0, sb, pend_cd, 0, pc0, dev_h, dev_d, cpu_done))

        if dev_h is None:
            yield (f"DEV:read_DRAM(head)={dram_h}", (dram_d, dram_h, dc_d, dc_h, dirty_d, dirty_h, sb, pend_cd, pend_ch, pc0, dram_h, dev_d, cpu_done))
        elif dev_h == 1 and dev_d is None:
            yield (f"DEV:read_DRAM(desc)={dram_d}", (dram_d, dram_h, dc_d, dc_h, dirty_d, dirty_h, sb, pend_cd, pend_ch, pc0, dev_h, dram_d, cpu_done))

    def forbidden(s):
        dram_h = s[1]
        dev_h = s[10]
        dev_d = s[11]
        cpu_done = s[12]
        return (dev_h == 1 and dev_d == 0) or (cpu_done == 1 and dram_h == 0)

    return bfs_explore(init, step, forbidden)


def check_04_icache(dc_cvau=True, dsb_after_cvau=True, ic_ivau=True, dsb_after_ivau=True, isb_p0=True, isb_p1=True, idc=False):
    p0_ops = ["str_code"]
    if dc_cvau and not idc:
        p0_ops.append("dc_cvau")
    if dsb_after_cvau:
        p0_ops.append("dsb_ish_1")
    if ic_ivau:
        p0_ops.append("ic_ivau")
    if dsb_after_ivau:
        p0_ops.append("dsb_ish_2")
    if isb_p0:
        p0_ops.append("isb")
    p0_ops.append("ifetch")
    p0_ops.append("stlr_ready")
    p0_ops = tuple(p0_ops)

    p1_ops = ("ldar_ready", "isb", "ifetch") if isb_p1 else ("ldar_ready", "ifetch")

    init = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, None, None)

    def step(s):
        pou, dcache, d_dirty, sb_code, ic0, ic1, pf0, pf1, pend_cvau, pend_ivau, ready, pc0, pc1, p1_r_ready, p0_f, p1_f = s

        if sb_code == 1:
            next_pou = 1 if idc else pou
            next_dirty = 0 if idc else 1
            yield ("SB:drain(code->dcache)", (next_pou, 1, next_dirty, 0, ic0, ic1, pf0, pf1, pend_cvau, pend_ivau, ready, pc0, pc1, p1_r_ready, p0_f, p1_f))

        if ic0 == -1:
            yield (f"IC0:refill({pou})", (pou, dcache, d_dirty, sb_code, pou, ic1, pf0, pf1, pend_cvau, pend_ivau, ready, pc0, pc1, p1_r_ready, p0_f, p1_f))
        if ic1 == -1:
            yield (f"IC1:refill({pou})", (pou, dcache, d_dirty, sb_code, ic0, pou, pf0, pf1, pend_cvau, pend_ivau, ready, pc0, pc1, p1_r_ready, p0_f, p1_f))

        if pf0 == -1:
            src0 = ic0 if ic0 != -1 else pou
            yield (f"PF0:prefetch({src0})", (pou, dcache, d_dirty, sb_code, ic0, ic1, src0, pf1, pend_cvau, pend_ivau, ready, pc0, pc1, p1_r_ready, p0_f, p1_f))
        if pf1 == -1:
            src1 = ic1 if ic1 != -1 else pou
            yield (f"PF1:prefetch({src1})", (pou, dcache, d_dirty, sb_code, ic0, ic1, pf0, src1, pend_cvau, pend_ivau, ready, pc0, pc1, p1_r_ready, p0_f, p1_f))

        if pend_cvau == 1:
            yield ("DC:clean_PoU", (dcache, dcache, 0, sb_code, ic0, ic1, pf0, pf1, 0, pend_ivau, ready, pc0, pc1, p1_r_ready, p0_f, p1_f))
        if pend_ivau == 1:
            yield ("IC:inv_PoU", (pou, dcache, d_dirty, sb_code, -1, -1, pf0, pf1, pend_cvau, 0, ready, pc0, pc1, p1_r_ready, p0_f, p1_f))

        if pc0 < len(p0_ops):
            op = p0_ops[pc0]
            if op == "str_code":
                yield ("P0:STR(code=1)", (pou, dcache, d_dirty, 1, ic0, ic1, pf0, pf1, pend_cvau, pend_ivau, ready, pc0 + 1, pc1, p1_r_ready, p0_f, p1_f))
            elif op == "dc_cvau":
                if sb_code == 0:
                    yield ("P0:DC_CVAU(code)", (pou, dcache, d_dirty, sb_code, ic0, ic1, pf0, pf1, 1, pend_ivau, ready, pc0 + 1, pc1, p1_r_ready, p0_f, p1_f))
            elif op == "dsb_ish_1":
                if sb_code == 0 and pend_cvau == 0:
                    yield ("P0:DSB_ISH(post_cvau)", (pou, dcache, d_dirty, sb_code, ic0, ic1, pf0, pf1, pend_cvau, pend_ivau, ready, pc0 + 1, pc1, p1_r_ready, p0_f, p1_f))
            elif op == "ic_ivau":
                yield ("P0:IC_IVAU(code)", (pou, dcache, d_dirty, sb_code, ic0, ic1, pf0, pf1, pend_cvau, 1, ready, pc0 + 1, pc1, p1_r_ready, p0_f, p1_f))
            elif op == "dsb_ish_2":
                if pend_ivau == 0:
                    yield ("P0:DSB_ISH(post_ivau)", (pou, dcache, d_dirty, sb_code, ic0, ic1, pf0, pf1, pend_cvau, pend_ivau, ready, pc0 + 1, pc1, p1_r_ready, p0_f, p1_f))
            elif op == "isb":
                yield ("P0:ISB", (pou, dcache, d_dirty, sb_code, ic0, ic1, -1, pf1, pend_cvau, pend_ivau, ready, pc0 + 1, pc1, p1_r_ready, p0_f, p1_f))
            elif op == "ifetch":
                val = pf0 if pf0 != -1 else (ic0 if ic0 != -1 else pou)
                yield (f"P0:IFETCH={val}", (pou, dcache, d_dirty, sb_code, ic0, ic1, pf0, pf1, pend_cvau, pend_ivau, ready, pc0 + 1, pc1, p1_r_ready, val, p1_f))
            elif op == "stlr_ready":
                if sb_code == 0:
                    yield ("P0:STLR(ready=1)", (pou, dcache, d_dirty, sb_code, ic0, ic1, pf0, pf1, pend_cvau, pend_ivau, 1, pc0 + 1, pc1, p1_r_ready, p0_f, p1_f))

        if pc1 < len(p1_ops):
            op = p1_ops[pc1]
            if op == "ldar_ready":
                yield (f"P1:LDAR(ready)={ready}", (pou, dcache, d_dirty, sb_code, ic0, ic1, pf0, pf1, pend_cvau, pend_ivau, ready, pc0, pc1 + 1, ready, p0_f, p1_f))
            elif op == "isb":
                yield ("P1:ISB", (pou, dcache, d_dirty, sb_code, ic0, ic1, pf0, -1, pend_cvau, pend_ivau, ready, pc0, pc1 + 1, p1_r_ready, p0_f, p1_f))
            elif op == "ifetch":
                val = pf1 if pf1 != -1 else (ic1 if ic1 != -1 else pou)
                yield (f"P1:IFETCH={val}", (pou, dcache, d_dirty, sb_code, ic0, ic1, pf0, pf1, pend_cvau, pend_ivau, ready, pc0, pc1 + 1, p1_r_ready, p0_f, val))

    def forbidden(s):
        p1_r_ready = s[13]
        p0_f = s[14]
        p1_f = s[15]
        return p0_f == 0 or (p1_r_ready == 1 and p1_f == 0)

    return bfs_explore(init, step, forbidden)


def check_05_bbm(do_break=True, dsb_ishst=True, do_tlbi=True, dsb_ish=True, isb_p0=True, isb_p1=True):
    ops = []
    if do_break:
        ops.append("break_pte")
    if dsb_ishst:
        ops.append("dsb_ishst")
    if do_tlbi:
        ops.append("tlbi_vae1is")
    if dsb_ish:
        ops.append("dsb_ish")
    if isb_p0:
        ops.append("isb")
    ops.append("make_pte")
    ops.append("p0_trans")
    ops.append("stlr_done")
    ops = tuple(ops)

    p1_ops = ("ldar_done", "isb", "p1_trans") if isb_p1 else ("ldar_done", "p1_trans")

    init = (1, 1, None, frozenset([1]), frozenset([1]), 1, 1, 0, 0, 0, 0, 0, 0, None, None)

    def step(s):
        pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0, pc1, p0_obs, p1_obs = s

        if sb_pte is not None:
            nv, npa = sb_pte
            yield (f"SB:drain_pte(v={nv},pa={npa})", (nv, npa, None, tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0, pc1, p0_obs, p1_obs))

        if pte_v == 1:
            if pte_pa not in tlb0:
                yield (f"PTW0:fill(pa={pte_pa})", (pte_v, pte_pa, sb_pte, tlb0 | {pte_pa}, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0, pc1, p0_obs, p1_obs))
            if pte_pa not in tlb1:
                yield (f"PTW1:fill(pa={pte_pa})", (pte_v, pte_pa, sb_pte, tlb0, tlb1 | {pte_pa}, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0, pc1, p0_obs, p1_obs))

        if pf0 == -1 and tlb0:
            for pa in sorted(tlb0):
                yield (f"PF0:spec_trans(pa={pa})", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pa, pf1, inv0, inv1, pend_tlbi, done, pc0, pc1, p0_obs, p1_obs))
        if pf1 == -1 and tlb1:
            for pa in sorted(tlb1):
                yield (f"PF1:spec_trans(pa={pa})", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, pa, inv0, inv1, pend_tlbi, done, pc0, pc1, p0_obs, p1_obs))

        if pend_tlbi == 1:
            if inv0 == 0:
                yield ("TLBI:flush_PE0", (pte_v, pte_pa, sb_pte, frozenset(), tlb1, pf0, pf1, 1, inv1, 0 if inv1 == 1 else 1, done, pc0, pc1, p0_obs, p1_obs))
            if inv1 == 0:
                yield ("TLBI:flush_PE1", (pte_v, pte_pa, sb_pte, tlb0, frozenset(), pf0, pf1, inv0, 1, 0 if inv0 == 1 else 1, done, pc0, pc1, p0_obs, p1_obs))

        if pc0 < len(ops):
            op = ops[pc0]
            if op == "break_pte":
                yield ("P0:STR(pte=0)", (pte_v, pte_pa, (0, 0), tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0 + 1, pc1, p0_obs, p1_obs))
            elif op == "dsb_ishst":
                if sb_pte is None:
                    yield ("P0:DSB_ISHST", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0 + 1, pc1, p0_obs, p1_obs))
            elif op == "tlbi_vae1is":
                yield ("P0:TLBI_VAE1IS", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, pf1, 0, 0, 1, done, pc0 + 1, pc1, p0_obs, p1_obs))
            elif op == "dsb_ish":
                if pend_tlbi == 0:
                    yield ("P0:DSB_ISH", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0 + 1, pc1, p0_obs, p1_obs))
            elif op == "isb":
                yield ("P0:ISB", (pte_v, pte_pa, sb_pte, tlb0, tlb1, -1, pf1, inv0, inv1, pend_tlbi, done, pc0 + 1, pc1, p0_obs, p1_obs))
            elif op == "make_pte":
                yield ("P0:STR(pte=valid,pa=2)", (pte_v, pte_pa, (1, 2), tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0 + 1, pc1, p0_obs, p1_obs))
            elif op == "p0_trans":
                if pf0 != -1:
                    yield (f"P0:TRANS_VA(pa={pf0})", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0 + 1, pc1, pf0, p1_obs))
                elif tlb0:
                    for pa in sorted(tlb0):
                        yield (f"P0:TRANS_VA(pa={pa})", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0 + 1, pc1, pa, p1_obs))
            elif op == "stlr_done":
                if sb_pte is None:
                    yield ("P0:STLR(done=1)", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, 1, pc0 + 1, pc1, p0_obs, p1_obs))

        if pc1 < len(p1_ops):
            op = p1_ops[pc1]
            if op == "ldar_done":
                if done == 1 or pc1 == 0:
                    if done == 1:
                        yield ("P1:LDAR(done)=1", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0, pc1 + 1, p0_obs, p1_obs))
            elif op == "isb":
                yield ("P1:ISB", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, -1, inv0, inv1, pend_tlbi, done, pc0, pc1 + 1, p0_obs, p1_obs))
            elif op == "p1_trans":
                if pf1 != -1:
                    yield (f"P1:TRANS_VA(pa={pf1})", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0, pc1 + 1, p0_obs, pf1))
                elif tlb1:
                    for pa in sorted(tlb1):
                        yield (f"P1:TRANS_VA(pa={pa})", (pte_v, pte_pa, sb_pte, tlb0, tlb1, pf0, pf1, inv0, inv1, pend_tlbi, done, pc0, pc1 + 1, p0_obs, pa))

    def forbidden(s):
        tlb0, tlb1 = s[3], s[4]
        done = s[10]
        p0_obs, p1_obs = s[13], s[14]
        dual_valid = len(tlb0) > 1 or len(tlb1) > 1
        stale_after_done = (done == 1 and (1 in tlb0 or 1 in tlb1))
        return dual_valid or stale_after_done or p0_obs == 1 or p1_obs == 1

    return bfs_explore(init, step, forbidden)


def check_06_gicv3(write_icenabler=True, icenabler_val=2, bar="dsb_sy", poll_rwp=True, rwp_mask_bit31=True, eoimode1=False, write_dir=False):
    if bar not in ("dsb_sy", "dsb_ish", "dmb_sy", "none"):
        raise ValueError(f"unknown gicv3 barrier '{bar}'")

    ops = []
    if write_icenabler:
        ops.append("icenabler")
    if bar != "none":
        ops.append(bar)
    if poll_rwp:
        ops.append("poll_rwp")
    ops.append("eoir1")
    if write_dir:
        ops.append("dir")
    ops = tuple(ops)

    init = (1, None, 1, 0, 0, 0, 0, 0, None, 1, 0)

    def step(s):
        gicd_en, mmio_buf, line_hi, rwp, dis_pend, pc0, eoi_ack, storm, p1_en, active_irq, dup_dir = s

        if mmio_buf is not None:
            if mmio_buf & 2:
                yield ("BUS:deliver_ICENABLER(W1C_bit1)", (gicd_en, None, line_hi, 1, 1, pc0, eoi_ack, storm, p1_en, active_irq, dup_dir))
            else:
                yield ("BUS:deliver_ICENABLER(noop_0)", (gicd_en, None, line_hi, 0, 0, pc0, eoi_ack, storm, p1_en, active_irq, dup_dir))

        if dis_pend == 1:
            yield ("GICD:apply_disable_RWP0", (0, mmio_buf, line_hi, 0, 0, pc0, eoi_ack, storm, p1_en, active_irq, dup_dir))

        if pc0 < len(ops):
            op = ops[pc0]
            if op == "icenabler":
                yield (f"P0:STR(GICD_ICENABLER1={icenabler_val})", (gicd_en, icenabler_val, line_hi, rwp, dis_pend, pc0 + 1, eoi_ack, storm, p1_en, active_irq, dup_dir))
            elif op == "dsb_sy":
                if mmio_buf is None:
                    yield ("P0:DSB_SY", (gicd_en, mmio_buf, line_hi, rwp, dis_pend, pc0 + 1, eoi_ack, storm, p1_en, active_irq, dup_dir))
            elif op in ("dsb_ish", "dmb_sy"):
                yield (f"P0:{op.upper()}", (gicd_en, mmio_buf, line_hi, rwp, dis_pend, pc0 + 1, eoi_ack, storm, p1_en, active_irq, dup_dir))
            elif op == "poll_rwp":
                if (not rwp_mask_bit31) or (rwp == 0):
                    yield ("P0:POLL(RWP==0)", (gicd_en, mmio_buf, line_hi, rwp, dis_pend, pc0 + 1, eoi_ack, storm, p1_en, active_irq, dup_dir))
            elif op == "eoir1":
                new_storm = 1 if (line_hi == 1 and gicd_en == 1) else storm
                next_active = active_irq if eoimode1 else 0
                yield (f"P0:EOIR1(storm={new_storm})", (gicd_en, mmio_buf, line_hi, rwp, dis_pend, pc0 + 1, 33, new_storm, p1_en, next_active, dup_dir))
            elif op == "dir":
                next_dup = 1 if (not eoimode1 or active_irq == 0) else dup_dir
                yield ("P0:DIR_EL1", (gicd_en, mmio_buf, line_hi, rwp, dis_pend, pc0 + 1, eoi_ack, storm, p1_en, 0, next_dup))

        if eoi_ack == 33 and p1_en is None:
            yield (f"P1:LDR(gicd_en)={gicd_en}", (gicd_en, mmio_buf, line_hi, rwp, dis_pend, pc0, eoi_ack, storm, gicd_en, active_irq, dup_dir))

    def forbidden(s):
        return s[7] == 1 or (s[6] == 33 and s[8] == 1) or (s[5] == len(ops) and s[9] == 1) or s[10] == 1

    return bfs_explore(init, step, forbidden)


def check_07_smmuv3(
    clear_ste=True,
    dsb_oshst=True,
    cmd_cfgi=True,
    sync_after_cfgi=True,
    cmd_atc_inv=True,
    enq_sync=True,
    wait_sync=True,
    ring_doorbell=True,
    sync_before_atc=False,
):
    ops = []
    if clear_ste:
        ops.append("clear_ste")
    if dsb_oshst:
        ops.append("dsb_oshst")
    if cmd_cfgi:
        ops.append("enq_cfgi")
    if sync_after_cfgi and not sync_before_atc:
        ops.append("enq_sync")
        if ring_doorbell:
            ops.append("doorbell")
        if wait_sync:
            ops.append("wait_sync")
    if sync_before_atc:
        if sync_after_cfgi:
            ops.append("enq_sync")
        if ring_doorbell:
            ops.append("doorbell")
        if wait_sync:
            ops.append("wait_sync")
        if cmd_atc_inv:
            ops.append("enq_atc_inv")
    else:
        if cmd_atc_inv:
            ops.append("enq_atc_inv")
        if enq_sync:
            ops.append("enq_sync")
        if ring_doorbell:
            ops.append("doorbell")
        if wait_sync:
            ops.append("wait_sync")
    ops.append("reuse")
    ops = tuple(ops)

    init = (1, 0, 1, 1, frozenset(), frozenset(), 0, 0, 0, 1, 0, 0, 0)

    def step(s):
        ste_mem, sb_ste, ste_cache, ats_v, queued, inflight, sync_queued, sync_done, doorbell, owner, pc0, uaf, hang = s

        if sb_ste == 1:
            yield ("SB:drain(STE.V=0)", (0, 0, ste_cache, ats_v, queued, inflight, sync_queued, sync_done, doorbell, owner, pc0, uaf, hang))

        if ste_cache == 1 and ats_v == 0:
            yield ("SMMU:ATS_refill", (ste_mem, sb_ste, ste_cache, 1, queued, inflight, sync_queued, sync_done, doorbell, owner, pc0, uaf, hang))

        if ats_v == 1:
            new_uaf = 1 if owner == 2 else uaf
            yield (f"EP:ATS_DMA_write(owner={owner})", (ste_mem, sb_ste, ste_cache, ats_v, queued, inflight, sync_queued, sync_done, doorbell, owner, pc0, new_uaf, hang))

        if doorbell == 1:
            if queued:
                yield ("SMMU:fetch_cmds", (ste_mem, sb_ste, ste_cache, ats_v, frozenset(), inflight | queued, sync_queued, sync_done, doorbell, owner, pc0, uaf, hang))
            for cmd in sorted(inflight):
                rest = inflight - {cmd}
                if cmd == "CFGI_STE":
                    yield (f"SMMU:exec_CFGI_STE(ste={ste_mem})", (ste_mem, sb_ste, ste_mem, ats_v, queued, rest, sync_queued, sync_done, doorbell, owner, pc0, uaf, hang))
                elif cmd == "ATC_INV":
                    yield ("SMMU:exec_ATC_INV", (ste_mem, sb_ste, ste_cache, 0, queued, rest, sync_queued, sync_done, doorbell, owner, pc0, uaf, hang))
            if sync_queued == 1 and not queued and not inflight:
                yield ("SMMU:exec_CMD_SYNC", (ste_mem, sb_ste, ste_cache, ats_v, queued, inflight, 0, 1, doorbell, owner, pc0, uaf, hang))

        if pc0 < len(ops):
            op = ops[pc0]
            if op == "clear_ste":
                yield ("P0:STR(STE.V=0)", (ste_mem, 1, ste_cache, ats_v, queued, inflight, sync_queued, sync_done, doorbell, owner, pc0 + 1, uaf, hang))
            elif op == "dsb_oshst":
                if sb_ste == 0:
                    yield ("P0:DSB_OSHST", (ste_mem, sb_ste, ste_cache, ats_v, queued, inflight, sync_queued, sync_done, doorbell, owner, pc0 + 1, uaf, hang))
            elif op == "enq_cfgi":
                yield ("P0:ENQ(CMD_CFGI_STE)", (ste_mem, sb_ste, ste_cache, ats_v, queued | {"CFGI_STE"}, inflight, sync_queued, sync_done, doorbell, owner, pc0 + 1, uaf, hang))
            elif op == "enq_atc_inv":
                yield ("P0:ENQ(CMD_ATC_INV)", (ste_mem, sb_ste, ste_cache, ats_v, queued | {"ATC_INV"}, inflight, sync_queued, sync_done, doorbell, owner, pc0 + 1, uaf, hang))
            elif op == "enq_sync":
                yield ("P0:ENQ(CMD_SYNC)", (ste_mem, sb_ste, ste_cache, ats_v, queued, inflight, 1, 0, doorbell, owner, pc0 + 1, uaf, hang))
            elif op == "doorbell":
                yield ("P0:STLR(CMDQ_PROD)", (ste_mem, sb_ste, ste_cache, ats_v, queued, inflight, sync_queued, sync_done, 1, owner, pc0 + 1, uaf, hang))
            elif op == "wait_sync":
                if sync_done == 1:
                    yield ("P0:WAIT(CMDQ_CONS==PROD)", (ste_mem, sb_ste, ste_cache, ats_v, queued, inflight, sync_queued, sync_done, doorbell, owner, pc0 + 1, uaf, hang))
                elif doorbell == 0:
                    yield ("P0:WAIT_HANG(no_doorbell)", (ste_mem, sb_ste, ste_cache, ats_v, queued, inflight, sync_queued, sync_done, doorbell, owner, pc0, uaf, 1))
            elif op == "reuse":
                yield ("P0:REUSE_PAGE(owner=2)", (ste_mem, sb_ste, ste_cache, ats_v, queued, inflight, sync_queued, sync_done, doorbell, 2, pc0 + 1, uaf, hang))

    def forbidden(s):
        return s[11] == 1 or s[12] == 1

    return bfs_explore(init, step, forbidden)


def check_08_sgi(barrier="dsb_sy", sgi_val=16777217, p1_iar=True, p1_isb=True):
    if barrier not in ("dsb_sy", "dsb_ish", "dsb_ishst", "dmb_ishst", "none"):
        raise ValueError(f"unknown sgi barrier '{barrier}'")

    init = (0, 0, 0, 0, 0, 0, 0, None)

    def step(s):
        mem_msg, sb_msg, sgi_pend, sgi_deliv, pc0, p1_acked, p1_synced, p1_r = s

        if sb_msg == 1:
            yield ("SB:drain(msg=1)", (1, 0, sgi_pend, sgi_deliv, pc0, p1_acked, p1_synced, p1_r))

        if sgi_pend == 1 and sgi_deliv == 0:
            yield ("GIC:deliver_SGI", (mem_msg, sb_msg, 0, 1, pc0, p1_acked, p1_synced, p1_r))

        if pc0 == 0:
            yield ("P0:STR(msg=1)", (mem_msg, 1, sgi_pend, sgi_deliv, 1, p1_acked, p1_synced, p1_r))
        elif pc0 == 1:
            if barrier == "dsb_sy":
                if sb_msg == 0:
                    yield ("P0:DSB_SY", (mem_msg, sb_msg, sgi_pend, sgi_deliv, 2, p1_acked, p1_synced, p1_r))
            elif barrier in ("dsb_ish", "dsb_ishst", "dmb_ishst"):
                yield (f"P0:{barrier.upper()}", (mem_msg, sb_msg, sgi_pend, sgi_deliv, 2, p1_acked, p1_synced, p1_r))
            else:
                if sgi_val != 0:
                    yield (f"P0:MSR(ICC_SGI1R_EL1={sgi_val})", (mem_msg, sb_msg, 1, sgi_deliv, 2, p1_acked, p1_synced, p1_r))
        elif pc0 == 2 and barrier != "none":
            if sgi_val != 0:
                yield (f"P0:MSR(ICC_SGI1R_EL1={sgi_val})", (mem_msg, sb_msg, 1, sgi_deliv, 3, p1_acked, p1_synced, p1_r))

        if sgi_deliv == 1:
            if p1_iar and p1_acked == 0:
                yield ("P1:MRS(ICC_IAR1_EL1)", (mem_msg, sb_msg, sgi_pend, sgi_deliv, pc0, 1, p1_synced, p1_r))
            elif p1_isb and p1_synced == 0 and (p1_acked == 1 or not p1_iar):
                yield ("P1:ISB", (mem_msg, sb_msg, sgi_pend, sgi_deliv, pc0, p1_acked, 1, p1_r))
            elif p1_r is None and (p1_synced == 1 or not p1_isb) and (p1_acked == 1 or not p1_iar):
                yield (f"P1:LDR(msg)={mem_msg}", (mem_msg, sb_msg, sgi_pend, sgi_deliv, pc0, p1_acked, p1_synced, mem_msg))

    def forbidden(s):
        if sgi_val == 0 and s[4] >= (2 if barrier != "none" else 1):
            return True
        return s[3] == 1 and s[7] == 0

    return bfs_explore(init, step, forbidden)


def check_09_mcs_lock(p0_bar="dmb_ishst", use_stlr=True, use_ldar=True, p1_bar="dmb_ishld", has_rel=True):
    valid_p0 = ("dmb_ishst", "dmb_ishld", "none")
    valid_p1 = ("dmb_ishld", "dmb_ishst", "none")
    if p0_bar not in valid_p0:
        raise ValueError(f"unknown p0_bar '{p0_bar}'")
    if p1_bar not in valid_p1:
        raise ValueError(f"unknown p1_bar '{p1_bar}'")

    p0_ops = [("str", "data", 1, False)]
    if p0_bar != "none":
        p0_ops.append((p0_bar,))
    if has_rel:
        p0_ops.append(("str", "locked", 0, use_stlr))
    p0_ops = tuple(p0_ops)
    n0 = len(p0_ops)

    init = (0, 1, (), 0, 0, None, None)

    def step(s):
        mem_data, mem_lock, sb, pc0, issued1, r_lock, r_data = s
        if pc0 < n0:
            op = p0_ops[pc0]
            if op[0] == "str":
                _, addr, val, is_rel = op
                lbl = f"P0:STLR({addr}={val})" if is_rel else f"P0:STR({addr}={val})"
                yield (lbl, (mem_data, mem_lock, sb + ((addr, val, is_rel),), pc0 + 1, issued1, r_lock, r_data))
            elif op[0] == "dmb_ishst":
                if not sb:
                    yield ("P0:DMB_ISHST", (mem_data, mem_lock, sb, pc0 + 1, issued1, r_lock, r_data))
            elif op[0] == "dmb_ishld":
                yield ("P0:DMB_ISHLD", (mem_data, mem_lock, sb, pc0 + 1, issued1, r_lock, r_data))

        for idx, (addr, val, is_rel) in enumerate(sb):
            blocked = False
            for j in range(idx):
                if sb[j][2] or is_rel:
                    blocked = True
                    break
            if not blocked:
                new_sb = sb[:idx] + sb[idx + 1:]
                nd = val if addr == "data" else mem_data
                nl = val if addr == "locked" else mem_lock
                yield (f"SB:drain({addr}={val})", (nd, nl, new_sb, pc0, issued1, r_lock, r_data))

        lock_idx = 0
        has_p1_bar = (p1_bar != "none")
        bar_idx = 1 if has_p1_bar else -1
        data_idx = 2 if has_p1_bar else 1

        if not (issued1 & (1 << lock_idx)):
            lbl = "P1:LDAR(locked)" if use_ldar else "P1:LDR(locked)"
            yield (f"{lbl}={mem_lock}", (mem_data, mem_lock, sb, pc0, issued1 | (1 << lock_idx), mem_lock, r_data))

        if has_p1_bar and (issued1 & (1 << lock_idx)) and not (issued1 & (1 << bar_idx)):
            yield (f"P1:{p1_bar.upper()}", (mem_data, mem_lock, sb, pc0, issued1 | (1 << bar_idx), r_lock, r_data))

        if not (issued1 & (1 << data_idx)):
            can_issue = True
            if (use_ldar or p1_bar == "dmb_ishld") and not (issued1 & (1 << lock_idx)):
                can_issue = False
            if p1_bar == "dmb_ishld" and not (issued1 & (1 << bar_idx)):
                can_issue = False
            if can_issue:
                yield (f"P1:LDR(data)={mem_data}", (mem_data, mem_lock, sb, pc0, issued1 | (1 << data_idx), r_lock, mem_data))

    def forbidden(s):
        if not has_rel and s[3] == n0:
            return True
        return s[5] == 0 and s[6] == 0

    return bfs_explore(init, step, forbidden)


def check_10_asid_rollover(pre_bar="dsb_ishst", do_tlbi=True, asid_val=0x0001000000000000, post_bar="dsb_ish", sgi_val=16777217, p1_iar=True, p1_isb=True, do_pte_str=True):
    valid_pre = ("dsb_ishst", "dmb_ishst", "none")
    valid_post = ("dsb_ish", "dsb_sy", "dmb_ish", "none")
    if pre_bar not in valid_pre:
        raise ValueError(f"unknown pre_bar '{pre_bar}'")
    if post_bar not in valid_post:
        raise ValueError(f"unknown post_bar '{post_bar}'")

    ops = []
    if do_pte_str:
        ops.append("str_pte")
    if pre_bar != "none":
        ops.append(pre_bar)
    if do_tlbi:
        ops.append("tlbi_aside1is")
    if post_bar != "none":
        ops.append(post_bar)
    ops.append("send_sgi")
    ops = tuple(ops)

    init = (1, None, frozenset([1]), frozenset([1]), 1, 0, 0, 0, 0, 0, 0, 0, 0, None)

    def step(s):
        pte_mem, sb_pte, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0, p1_acked, p1_synced, p1_obs = s

        if sb_pte is not None:
            yield (f"SB:drain_pte(pa={sb_pte})", (sb_pte, None, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0, p1_acked, p1_synced, p1_obs))

        if pte_mem not in tlb1:
            yield (f"PTW1:fill(pa={pte_mem})", (pte_mem, sb_pte, tlb0, tlb1 | {pte_mem}, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0, p1_acked, p1_synced, p1_obs))

        if pf1 == -1 and tlb1:
            for pa in sorted(tlb1):
                yield (f"PF1:spec_trans(pa={pa})", (pte_mem, sb_pte, tlb0, tlb1, pa, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0, p1_acked, p1_synced, p1_obs))

        if pend_tlbi == 1:
            if inv0 == 0:
                yield ("TLBI:flush_PE0", (pte_mem, sb_pte, frozenset(), tlb1, pf1, 1, inv1, 0 if inv1 == 1 else 1, sgi_pend, sgi_deliv, pc0, p1_acked, p1_synced, p1_obs))
            if inv1 == 0:
                yield ("TLBI:flush_PE1", (pte_mem, sb_pte, tlb0, frozenset(), pf1, inv0, 1, 0 if inv0 == 1 else 1, sgi_pend, sgi_deliv, pc0, p1_acked, p1_synced, p1_obs))

        if sgi_pend == 1 and sgi_deliv == 0:
            yield ("GIC:deliver_SGI", (pte_mem, sb_pte, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, 0, 1, pc0, p1_acked, p1_synced, p1_obs))

        if pc0 < len(ops):
            op = ops[pc0]
            if op == "str_pte":
                yield ("P0:STR(pte=2)", (pte_mem, 2, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0 + 1, p1_acked, p1_synced, p1_obs))
            elif op == "dsb_ishst":
                if sb_pte is None:
                    yield ("P0:DSB_ISHST", (pte_mem, sb_pte, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0 + 1, p1_acked, p1_synced, p1_obs))
            elif op == "dmb_ishst":
                yield ("P0:DMB_ISHST", (pte_mem, sb_pte, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0 + 1, p1_acked, p1_synced, p1_obs))
            elif op == "tlbi_aside1is":
                if (asid_val >> 48) == 1:
                    yield ("P0:TLBI_ASIDE1IS(asid=1)", (pte_mem, sb_pte, tlb0, tlb1, pf1, 0, 0, 1, sgi_pend, sgi_deliv, pc0 + 1, p1_acked, p1_synced, p1_obs))
                else:
                    yield (f"P0:TLBI_ASIDE1IS(wrong_asid={asid_val >> 48})", (pte_mem, sb_pte, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0 + 1, p1_acked, p1_synced, p1_obs))
            elif op in ("dsb_ish", "dsb_sy"):
                if pend_tlbi == 0 and sb_pte is None:
                    yield (f"P0:{op.upper()}", (pte_mem, sb_pte, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0 + 1, p1_acked, p1_synced, p1_obs))
            elif op == "dmb_ish":
                yield ("P0:DMB_ISH", (pte_mem, sb_pte, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0 + 1, p1_acked, p1_synced, p1_obs))
            elif op == "send_sgi":
                if sgi_val != 0:
                    yield (f"P0:MSR(ICC_SGI1R_EL1={sgi_val})", (pte_mem, sb_pte, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, 1, sgi_deliv, pc0 + 1, p1_acked, p1_synced, p1_obs))

        if sgi_deliv == 1:
            if p1_iar and p1_acked == 0:
                yield ("P1:MRS(ICC_IAR1_EL1)", (pte_mem, sb_pte, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0, 1, p1_synced, p1_obs))
            elif p1_isb and p1_synced == 0 and (p1_acked == 1 or not p1_iar):
                yield ("P1:ISB", (pte_mem, sb_pte, tlb0, tlb1, -1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0, p1_acked, 1, p1_obs))
            elif p1_obs is None and (p1_synced == 1 or not p1_isb) and (p1_acked == 1 or not p1_iar):
                if pf1 != -1:
                    yield (f"P1:LDR_VA(pa={pf1})", (pte_mem, sb_pte, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0, p1_acked, p1_synced, pf1))
                elif tlb1:
                    for pa in sorted(tlb1):
                        yield (f"P1:LDR_VA(pa={pa})", (pte_mem, sb_pte, tlb0, tlb1, pf1, inv0, inv1, pend_tlbi, sgi_pend, sgi_deliv, pc0, p1_acked, p1_synced, pa))

    def forbidden(s):
        if sgi_val == 0 and s[10] >= len(ops) - 1:
            return True
        if not do_pte_str and s[10] >= len(ops):
            return True
        return s[9] == 1 and s[13] == 1

    return bfs_explore(init, step, forbidden)


def check_11_slab_remote_free(do_scrub=True, p1_bar="dmb_ishst", use_stlr=True, use_ldar=True, p0_bar="dmb_ishld", has_rel=True):
    valid_p1 = ("dmb_ishst", "dmb_ishld", "none")
    valid_p0 = ("dmb_ishld", "dmb_ishst", "none")
    if p1_bar not in valid_p1:
        raise ValueError(f"unknown p1_bar '{p1_bar}'")
    if p0_bar not in valid_p0:
        raise ValueError(f"unknown p0_bar '{p0_bar}'")

    p1_ops = []
    if do_scrub:
        p1_ops.append(("str", "poison", 1, False))
    if p1_bar != "none":
        p1_ops.append((p1_bar,))
    if has_rel:
        p1_ops.append(("str", "head", 1, use_stlr))
    p1_ops = tuple(p1_ops)
    n1 = len(p1_ops)

    init = (0, 0, (), 0, 0, None, None)

    def step(s):
        mem_poison, mem_head, sb, pc1, issued0, r_head, r_poison = s
        if pc1 < n1:
            op = p1_ops[pc1]
            if op[0] == "str":
                _, addr, val, is_rel = op
                lbl = f"P1:STLR({addr}={val})" if is_rel else f"P1:STR({addr}={val})"
                yield (lbl, (mem_poison, mem_head, sb + ((addr, val, is_rel),), pc1 + 1, issued0, r_head, r_poison))
            elif op[0] == "dmb_ishst":
                if not sb:
                    yield ("P1:DMB_ISHST", (mem_poison, mem_head, sb, pc1 + 1, issued0, r_head, r_poison))
            elif op[0] == "dmb_ishld":
                yield ("P1:DMB_ISHLD", (mem_poison, mem_head, sb, pc1 + 1, issued0, r_head, r_poison))

        for idx, (addr, val, is_rel) in enumerate(sb):
            blocked = False
            for j in range(idx):
                if sb[j][2] or is_rel:
                    blocked = True
                    break
            if not blocked:
                new_sb = sb[:idx] + sb[idx + 1:]
                np = val if addr == "poison" else mem_poison
                nh = val if addr == "head" else mem_head
                yield (f"SB:drain({addr}={val})", (np, nh, new_sb, pc1, issued0, r_head, r_poison))

        head_idx = 0
        has_p0_bar = (p0_bar != "none")
        bar_idx = 1 if has_p0_bar else -1
        poison_idx = 2 if has_p0_bar else 1

        if not (issued0 & (1 << head_idx)):
            lbl = "P0:LDAR(head)" if use_ldar else "P0:LDR(head)"
            yield (f"{lbl}={mem_head}", (mem_poison, mem_head, sb, pc1, issued0 | (1 << head_idx), mem_head, r_poison))

        if has_p0_bar and (issued0 & (1 << head_idx)) and not (issued0 & (1 << bar_idx)):
            yield (f"P0:{p0_bar.upper()}", (mem_poison, mem_head, sb, pc1, issued0 | (1 << bar_idx), r_head, r_poison))

        if not (issued0 & (1 << poison_idx)):
            can_issue = True
            if (use_ldar or p0_bar == "dmb_ishld") and not (issued0 & (1 << head_idx)):
                can_issue = False
            if p0_bar == "dmb_ishld" and not (issued0 & (1 << bar_idx)):
                can_issue = False
            if can_issue:
                yield (f"P0:LDR(poison)={mem_poison}", (mem_poison, mem_head, sb, pc1, issued0 | (1 << poison_idx), r_head, mem_poison))

    def forbidden(s):
        if not has_rel and s[3] == n1:
            return True
        return s[5] == 1 and s[6] == 0

    return bfs_explore(init, step, forbidden)


def check_11_mpsc_cas(use_cas=True):
    init = (0, 0, 0, 0, 0)

    def step(s):
        head_mask, p1_done, p2_done, p1_obs, p2_obs = s
        if not p1_done:
            if use_cas:
                yield ("P1:CASAL(head|=1)", (head_mask | 1, 1, p2_done, head_mask, p2_obs))
            else:
                yield ("P1:LDR(head)", (head_mask, 2, p2_done, head_mask, p2_obs))
        if p1_done == 2:
            yield ("P1:STR(head=obs|1)", (p1_obs | 1, 1, p2_done, p1_obs, p2_obs))
        if not p2_done:
            if use_cas:
                yield ("P2:CASAL(head|=2)", (head_mask | 2, p1_done, 1, p1_obs, head_mask))
            else:
                yield ("P2:LDR(head)", (head_mask, p1_done, 2, p1_obs, head_mask))
        if p2_done == 2:
            yield ("P2:STR(head=obs|2)", (p2_obs | 2, p1_done, 1, p1_obs, p2_obs))

    def forbidden(s):
        return s[1] == 1 and s[2] == 1 and s[0] != 3

    return bfs_explore(init, step, forbidden)


def check_12_lazy_fp(p0_bar="dmb_ishst", use_stlr=True, use_ldar=True, p1_bar="dmb_ishld", fpen_enable=True, isb_after_fpen=True, has_rel=True):
    valid_p0 = ("dmb_ishst", "dmb_ishld", "none")
    valid_p1 = ("dmb_ishld", "dmb_ishst", "none")
    if p0_bar not in valid_p0:
        raise ValueError(f"unknown p0_bar '{p0_bar}'")
    if p1_bar not in valid_p1:
        raise ValueError(f"unknown p1_bar '{p1_bar}'")

    p0_ops = [("str", "bank", 1, False)]
    if p0_bar != "none":
        p0_ops.append((p0_bar,))
    if has_rel:
        p0_ops.append(("str", "mig", 1, use_stlr))
    p0_ops = tuple(p0_ops)
    n0 = len(p0_ops)

    init = (0, 0, (), 0, 0, 0, 0, None, None)

    def step(s):
        mem_bank, mem_mig, sb, pc0, issued1, fpen_w, fpen_sync, r_mig, r_bank = s
        if pc0 < n0:
            op = p0_ops[pc0]
            if op[0] == "str":
                _, addr, val, is_rel = op
                lbl = f"P0:STLR({addr}={val})" if is_rel else f"P0:STR({addr}={val})"
                yield (lbl, (mem_bank, mem_mig, sb + ((addr, val, is_rel),), pc0 + 1, issued1, fpen_w, fpen_sync, r_mig, r_bank))
            elif op[0] == "dmb_ishst":
                if not sb:
                    yield ("P0:DMB_ISHST", (mem_bank, mem_mig, sb, pc0 + 1, issued1, fpen_w, fpen_sync, r_mig, r_bank))
            elif op[0] == "dmb_ishld":
                yield ("P0:DMB_ISHLD", (mem_bank, mem_mig, sb, pc0 + 1, issued1, fpen_w, fpen_sync, r_mig, r_bank))

        for idx, (addr, val, is_rel) in enumerate(sb):
            blocked = False
            for j in range(idx):
                if sb[j][2] or is_rel:
                    blocked = True
                    break
            if not blocked:
                new_sb = sb[:idx] + sb[idx + 1:]
                nb = val if addr == "bank" else mem_bank
                nm = val if addr == "mig" else mem_mig
                yield (f"SB:drain({addr}={val})", (nb, nm, new_sb, pc0, issued1, fpen_w, fpen_sync, r_mig, r_bank))

        mig_idx = 0
        has_p1_bar = (p1_bar != "none")
        bar_idx = 1 if has_p1_bar else -1
        bank_idx = 2 if has_p1_bar else 1

        if not (issued1 & (1 << mig_idx)):
            lbl = "P1:LDAR(mig)" if use_ldar else "P1:LDR(mig)"
            yield (f"{lbl}={mem_mig}", (mem_bank, mem_mig, sb, pc0, issued1 | (1 << mig_idx), fpen_w, fpen_sync, mem_mig, r_bank))

        if has_p1_bar and (issued1 & (1 << mig_idx)) and not (issued1 & (1 << bar_idx)):
            yield (f"P1:{p1_bar.upper()}", (mem_bank, mem_mig, sb, pc0, issued1 | (1 << bar_idx), fpen_w, fpen_sync, r_mig, r_bank))

        if fpen_enable and (issued1 & (1 << mig_idx)) and (not has_p1_bar or (issued1 & (1 << bar_idx))) and fpen_w == 0:
            yield ("P1:MSR(CPACR_EL1,FPEN)", (mem_bank, mem_mig, sb, pc0, issued1, 1, fpen_sync, r_mig, r_bank))

        if isb_after_fpen and fpen_w == 1 and fpen_sync == 0:
            yield ("P1:ISB", (mem_bank, mem_mig, sb, pc0, issued1, fpen_w, 1, r_mig, r_bank))

        if not (issued1 & (1 << bank_idx)):
            can_issue = True
            if (use_ldar or p1_bar == "dmb_ishld") and not (issued1 & (1 << mig_idx)):
                can_issue = False
            if p1_bar == "dmb_ishld" and not (issued1 & (1 << bar_idx)):
                can_issue = False
            if fpen_enable and fpen_w == 0 and (issued1 & (1 << mig_idx)):
                can_issue = False
            if isb_after_fpen and fpen_enable and fpen_sync == 0 and (issued1 & (1 << mig_idx)):
                can_issue = False
            if can_issue:
                observed = mem_bank if (fpen_w == 1 and fpen_sync == 1) else 0
                yield (f"P1:LDR(bank)={observed}", (mem_bank, mem_mig, sb, pc0, issued1 | (1 << bank_idx), fpen_w, fpen_sync, r_mig, observed))

    def forbidden(s):
        if not has_rel and s[3] == n0:
            return True
        return s[7] == 1 and s[8] == 0

    return bfs_explore(init, step, forbidden)


def format_trace(trace):
    return " -> ".join(action for action, _ in trace[1:])


def run_negative_parser_selftest():
    bad_insn = "\n".join([
        "AArch64 01_spsc_ring_stlr_ldar",
        "{",
        "0:X1=desc; 0:X3=head;",
        "1:X1=head; 1:X3=desc;",
        "}",
        " P0 | P1 ;",
        " NOT_AN_INSN W0,W1 | LDAR W0,[X1] ;",
        "exists (1:X0=1 /\\ 1:X2=0)",
    ])
    ast, errs = parse_litmus_text(bad_insn, "01_spsc_ring_stlr_ldar")
    if ast is not None or not errs:
        raise RuntimeError("parser selftest failed: accepted unknown mnemonic")

    stripped_01 = "\n".join([
        "AArch64 01_spsc_ring_stlr_ldar",
        "{",
        "0:X1=desc; 0:X3=head;",
        "1:X1=head; 1:X3=desc;",
        "}",
        " P0 | P1 ;",
        " MOV W0,#1 | LDR W0,[X1] ;",
        " STR W0,[X1] | LDR W2,[X3] ;",
        " MOV W2,#1 | ;",
        " STR W2,[X3] | ;",
        "exists (1:X0=1 /\\ 1:X2=0)",
    ])
    ast2, errs2 = parse_litmus_text(stripped_01, "01_spsc_ring_stlr_ldar")
    if errs2 or ast2 is None:
        raise RuntimeError(f"parser selftest failed on valid stripped 01: {errs2}")
    res2 = check_01_mp(**derive_01_args(ast2))
    if res2["bad_count"] == 0:
        raise RuntimeError("parser-to-model selftest failed: stripped 01 falsely passed")

    for bad_fn in (
        lambda: check_01_mp(p0_bar="bogus"),
        lambda: check_02_sb(p0_bar="bogus"),
        lambda: check_03_noncoherent_dma(bar_mid="bogus"),
        lambda: check_06_gicv3(bar="bogus"),
        lambda: check_08_sgi(barrier="bogus"),
        lambda: check_09_mcs_lock(p0_bar="bogus"),
        lambda: check_10_asid_rollover(pre_bar="bogus"),
        lambda: check_11_slab_remote_free(p1_bar="bogus"),
        lambda: check_12_lazy_fp(p0_bar="bogus"),
    ):
        raised = False
        try:
            bad_fn()
        except ValueError:
            raised = True
        if not raised:
            raise RuntimeError("unknown barrier string did not raise ValueError")


def run_ast_mutant_regressions():
    cases = [
        (
            "08_sgi_dsb_sy_ordering",
            derive_08_args,
            check_08_sgi,
            "ast_08_drop_dsb_sy",
            "AArch64 08_sgi_dsb_sy_ordering\n{\n0:X1=msg;\n1:X1=msg; 1:X3=sgi_seen;\nmsg=0;\nsgi_seen=0;\n}\n P0 | P1 ;\n MOV W0,#1 | MRS X4,ICC_IAR1_EL1 ;\n STR W0,[X1] | ISB ;\n MOV W2,#16777217 | LDR W0,[X3] ;\n MSR ICC_SGI1R_EL1,X2 | LDR W2,[X1] ;\nexists (1:X0=1 /\\ 1:X2=0)",
        ),
        (
            "08_sgi_dsb_sy_ordering",
            derive_08_args,
            check_08_sgi,
            "ast_08_sgi_zero",
            "AArch64 08_sgi_dsb_sy_ordering\n{\n0:X1=msg;\n1:X1=msg; 1:X3=sgi_seen;\nmsg=0;\nsgi_seen=0;\n}\n P0 | P1 ;\n MOV W0,#1 | MRS X4,ICC_IAR1_EL1 ;\n STR W0,[X1] | ISB ;\n DSB SY | LDR W0,[X3] ;\n MOV W2,#0 | LDR W2,[X1] ;\n MSR ICC_SGI1R_EL1,X2 | ;\nexists (1:X0=1 /\\ 1:X2=0)",
        ),
        (
            "09_mcs_lock_handoff_stlr_ldar",
            derive_09_args,
            check_09_mcs_lock,
            "ast_09_drop_stlr_keep_dmb",
            "AArch64 09_mcs_lock_handoff_stlr_ldar\n{\n0:X1=shared_data; 0:X3=node_locked;\n1:X1=node_locked; 1:X3=shared_data;\nshared_data=0;\nnode_locked=1;\n}\n P0 | P1 ;\n MOV W0,#1 | LDAR W0,[X1] ;\n STR W0,[X1] | DMB ISHLD ;\n DMB ISHST | LDR W2,[X3] ;\nexists (1:X0=0 /\\ 1:X2=0)",
        ),
        (
            "09_mcs_lock_handoff_stlr_ldar",
            derive_09_args,
            check_09_mcs_lock,
            "ast_09_wrong_release_val_1",
            "AArch64 09_mcs_lock_handoff_stlr_ldar\n{\n0:X1=shared_data; 0:X3=node_locked;\n1:X1=node_locked; 1:X3=shared_data;\nshared_data=0;\nnode_locked=1;\n}\n P0 | P1 ;\n MOV W0,#1 | LDAR W0,[X1] ;\n STR W0,[X1] | DMB ISHLD ;\n DMB ISHST | LDR W2,[X3] ;\n MOV W2,#1 | ;\n STLR W2,[X3] | ;\nexists (1:X0=0 /\\ 1:X2=0)",
        ),
        (
            "09_mcs_lock_handoff_stlr_ldar",
            derive_09_args,
            check_09_mcs_lock,
            "ast_09_swap_data_after_unlock",
            "AArch64 09_mcs_lock_handoff_stlr_ldar\n{\n0:X1=shared_data; 0:X3=node_locked;\n1:X1=node_locked; 1:X3=shared_data;\nshared_data=0;\nnode_locked=1;\n}\n P0 | P1 ;\n MOV W2,#0 | LDAR W0,[X1] ;\n STLR W2,[X3] | DMB ISHLD ;\n DMB ISHST | LDR W2,[X3] ;\n MOV W0,#1 | ;\n STR W0,[X1] | ;\nexists (1:X0=0 /\\ 1:X2=0)",
        ),
        (
            "10_rmode_asid_rollover_tlbi_ipi",
            derive_10_args,
            check_10_asid_rollover,
            "ast_10_drop_pte_write",
            "AArch64 10_rmode_asid_rollover_tlbi_ipi\n{\n0:X1=pte;\n1:X1=va; 1:X3=sgi_seen;\npte=1;\nva=0x400000;\nsgi_seen=0;\n}\n P0 | P1 ;\n DSB ISHST | MRS X4,ICC_IAR1_EL1 ;\n TLBI VMALLE1IS,XZR | ISB ;\n DSB ISH | LDR W0,[X3] ;\n MOV W2,#16777217 | LDR W2,[X1] ;\n MSR ICC_SGI1R_EL1,X2 | ;\nexists (1:X0=1 /\\ 1:X2=1)",
        ),
        (
            "10_rmode_asid_rollover_tlbi_ipi",
            derive_10_args,
            check_10_asid_rollover,
            "ast_10_drop_tlbi",
            "AArch64 10_rmode_asid_rollover_tlbi_ipi\n{\n0:X1=pte;\n1:X1=va; 1:X3=sgi_seen;\npte=1;\nva=0x400000;\nsgi_seen=0;\n}\n P0 | P1 ;\n MOV W0,#2 | MRS X4,ICC_IAR1_EL1 ;\n STR W0,[X1] | ISB ;\n DSB ISHST | LDR W0,[X3] ;\n DSB ISH | LDR W2,[X1] ;\n MOV W2,#16777217 | ;\n MSR ICC_SGI1R_EL1,X2 | ;\nexists (1:X0=1 /\\ 1:X2=1)",
        ),
        (
            "10_rmode_asid_rollover_tlbi_ipi",
            derive_10_args,
            check_10_asid_rollover,
            "ast_10_drop_sgi_msr",
            "AArch64 10_rmode_asid_rollover_tlbi_ipi\n{\n0:X1=pte;\n1:X1=va; 1:X3=sgi_seen;\npte=1;\nva=0x400000;\nsgi_seen=0;\n}\n P0 | P1 ;\n MOV W0,#2 | MRS X4,ICC_IAR1_EL1 ;\n STR W0,[X1] | ISB ;\n DSB ISHST | LDR W0,[X3] ;\n TLBI VMALLE1IS,XZR | LDR W2,[X1] ;\n DSB ISH | ;\nexists (1:X0=1 /\\ 1:X2=1)",
        ),
        (
            "10_rmode_asid_rollover_tlbi_ipi",
            derive_10_args,
            check_10_asid_rollover,
            "ast_10_move_p1_isb_after_ldr",
            "AArch64 10_rmode_asid_rollover_tlbi_ipi\n{\n0:X1=pte;\n1:X1=va; 1:X3=sgi_seen;\npte=1;\nva=0x400000;\nsgi_seen=0;\n}\n P0 | P1 ;\n MOV W0,#2 | MRS X4,ICC_IAR1_EL1 ;\n STR W0,[X1] | LDR W0,[X3] ;\n DSB ISHST | LDR W2,[X1] ;\n TLBI VMALLE1IS,XZR | ISB ;\n DSB ISH | ;\n MOV W2,#16777217 | ;\n MSR ICC_SGI1R_EL1,X2 | ;\nexists (1:X0=1 /\\ 1:X2=1)",
        ),
        (
            "10_rmode_asid_rollover_tlbi_ipi",
            derive_10_args,
            check_10_asid_rollover,
            "ast_10_zero_asid_aside1is",
            "AArch64 10_rmode_asid_rollover_tlbi_ipi\n{\n0:X1=pte; 0:X6=asid;\n1:X1=va; 1:X3=sgi_seen;\npte=1;\nasid=0x0;\nva=0x400000;\nsgi_seen=0;\n}\n P0 | P1 ;\n MOV W0,#2 | MRS X4,ICC_IAR1_EL1 ;\n STR W0,[X1] | ISB ;\n DSB ISHST | LDR W0,[X3] ;\n TLBI ASIDE1IS,X6 | LDR W2,[X1] ;\n DSB ISH | ;\n MOV W2,#16777217 | ;\n MSR ICC_SGI1R_EL1,X2 | ;\nexists (1:X0=1 /\\ 1:X2=1)",
        ),
        (
            "11_percpu_slab_mpsc_remote_free",
            derive_11_args,
            check_11_slab_remote_free,
            "ast_11_drop_stlr_keep_dmb",
            "AArch64 11_percpu_slab_mpsc_remote_free\n{\n0:X1=remote_head; 0:X3=frame_poison;\n1:X1=frame_poison; 1:X3=remote_head;\nframe_poison=0;\nremote_head=0;\n}\n P0 | P1 ;\n LDAR W0,[X1] | MOV W0,#1 ;\n DMB ISHLD | STR W0,[X1] ;\n LDR W2,[X3] | DMB ISHST ;\nexists (0:X0=1 /\\ 0:X2=0)",
        ),
        (
            "11_percpu_slab_mpsc_remote_free",
            derive_11_args,
            check_11_slab_remote_free,
            "ast_11_swap_push_before_scrub",
            "AArch64 11_percpu_slab_mpsc_remote_free\n{\n0:X1=remote_head; 0:X3=frame_poison;\n1:X1=frame_poison; 1:X3=remote_head;\nframe_poison=0;\nremote_head=0;\n}\n P0 | P1 ;\n LDAR W0,[X1] | MOV W2,#1 ;\n DMB ISHLD | STLR W2,[X3] ;\n LDR W2,[X3] | DMB ISHST ;\n  | MOV W0,#1 ;\n  | STR W0,[X1] ;\nexists (0:X0=1 /\\ 0:X2=0)",
        ),
        (
            "12_lazy_fp_owner_cross_core_migrate",
            derive_12_args,
            check_12_lazy_fp,
            "ast_12_cpacr_zero_disables_fp",
            "AArch64 12_lazy_fp_owner_cross_core_migrate\n{\n0:X1=fp_bank; 0:X3=owner_migrated;\n1:X1=owner_migrated; 1:X3=fp_bank;\nfp_bank=0;\nowner_migrated=0;\n}\n P0 | P1 ;\n MOV W0,#1 | LDAR W0,[X1] ;\n STR W0,[X1] | DMB ISHLD ;\n DMB ISHST | MOV W4,#0x0 ;\n MOV W2,#1 | MSR CPACR_EL1,X4 ;\n STLR W2,[X3] | ISB ;\n  | LDR W2,[X3] ;\nexists (1:X0=1 /\\ 1:X2=0)",
        ),
        (
            "12_lazy_fp_owner_cross_core_migrate",
            derive_12_args,
            check_12_lazy_fp,
            "ast_12_cpacr_isb_after_ldr",
            "AArch64 12_lazy_fp_owner_cross_core_migrate\n{\n0:X1=fp_bank; 0:X3=owner_migrated;\n1:X1=owner_migrated; 1:X3=fp_bank;\nfp_bank=0;\nowner_migrated=0;\n}\n P0 | P1 ;\n MOV W0,#1 | LDAR W0,[X1] ;\n STR W0,[X1] | DMB ISHLD ;\n DMB ISHST | LDR W2,[X3] ;\n MOV W2,#1 | MOV W4,#0x00300000 ;\n STLR W2,[X3] | MSR CPACR_EL1,X4 ;\n  | ISB ;\nexists (1:X0=1 /\\ 1:X2=0)",
        ),
        (
            "12_lazy_fp_owner_cross_core_migrate",
            derive_12_args,
            check_12_lazy_fp,
            "ast_12_drop_stlr_keep_dmb",
            "AArch64 12_lazy_fp_owner_cross_core_migrate\n{\n0:X1=fp_bank; 0:X3=owner_migrated;\n1:X1=owner_migrated; 1:X3=fp_bank;\nfp_bank=0;\nowner_migrated=0;\n}\n P0 | P1 ;\n MOV W0,#1 | LDAR W0,[X1] ;\n STR W0,[X1] | DMB ISHLD ;\n DMB ISHST | MOV W4,#0x00300000 ;\n  | MSR CPACR_EL1,X4 ;\n  | ISB ;\n  | LDR W2,[X3] ;\nexists (1:X0=1 /\\ 1:X2=0)",
        ),
        (
            "12_lazy_fp_owner_cross_core_migrate",
            derive_12_args,
            check_12_lazy_fp,
            "ast_12_swap_mig_before_spill",
            "AArch64 12_lazy_fp_owner_cross_core_migrate\n{\n0:X1=fp_bank; 0:X3=owner_migrated;\n1:X1=owner_migrated; 1:X3=fp_bank;\nfp_bank=0;\nowner_migrated=0;\n}\n P0 | P1 ;\n MOV W2,#1 | LDAR W0,[X1] ;\n STLR W2,[X3] | DMB ISHLD ;\n DMB ISHST | MOV W4,#0x00300000 ;\n MOV W0,#1 | MSR CPACR_EL1,X4 ;\n STR W0,[X1] | ISB ;\n  | LDR W2,[X3] ;\nexists (1:X0=1 /\\ 1:X2=0)",
        ),
    ]
    caught = 0
    for stem, derive_fn, check_fn, name, text in cases:
        ast, errs = parse_litmus_text(text, stem)
        if errs or ast is None:
            raise RuntimeError(f"AST mutant {name} failed to parse: {errs}")
        res = check_fn(**derive_fn(ast))
        if res["bad_count"] == 0:
            raise RuntimeError(f"AST mutant {name} FALSE-PASS (states={res['states']})")
        print(f"CAUGHT {name}: states={res['states']} bad={res['bad_count']}")
        caught += 1
    mpsc_ok = check_11_mpsc_cas(True)
    if mpsc_ok["bad_count"] != 0:
        raise RuntimeError("MPSC CAS hardened model failed")
    print(f"PASS precision 11_mpsc_cas: states={mpsc_ok['states']} forbidden=0")
    mpsc_bad = check_11_mpsc_cas(False)
    if mpsc_bad["bad_count"] == 0:
        raise RuntimeError("MPSC non-atomic mutant FALSE-PASS")
    print(f"CAUGHT ast_11_mpsc_non_atomic_lost_free: states={mpsc_bad['states']} bad={mpsc_bad['bad_count']}")
    caught += 1
    return caught


def main():
    run_negative_parser_selftest()
    print("=== Brace OS Litmus AST Parsing & Validation ===")
    asts = {}
    syntax_ok = True
    for fname in EXPECTED_FILES:
        fpath = os.path.join(LITMUS_DIR, fname)
        if not os.path.isfile(fpath):
            print(f"FAIL syntax {fname}: missing file")
            syntax_ok = False
            continue
        ast, errs = parse_litmus_file(fpath)
        if errs or ast is None:
            print(f"FAIL syntax {fname}: {errs}")
            syntax_ok = False
        else:
            asts[fname] = ast
            print(f"PASS syntax+AST {fname}")

    if not syntax_ok:
        sys.exit(1)

    print("\n=== AST-Driven Exhaustive Finite-State Model Checking ===")
    suites = [
        (
            "01_spsc_ring_stlr_ldar",
            lambda: check_01_mp(**derive_01_args(asts["01_spsc_ring_stlr_ldar.litmus"])),
            [
                ("pos_stlr_only_p0_dmb_ishld_p1", lambda: check_01_mp("none", True, False, True)),
                ("pos_dmb_ishst_p0_ldar_p1", lambda: check_01_mp("dmb_ishst", False, True, False)),
            ],
            [
                ("mut_no_producer_order", lambda: check_01_mp("none", False, True, True)),
                ("mut_p0_dmb_ishld", lambda: check_01_mp("dmb_ishld", False, True, True)),
                ("mut_no_consumer_order", lambda: check_01_mp("dmb_ishst", True, False, False)),
            ],
        ),
        (
            "02_cons_armed_lost_wakeup",
            lambda: check_02_sb(**derive_02_args(asts["02_cons_armed_lost_wakeup.litmus"])),
            [
                ("pos_rcsc_stlr_ldar_no_dmb", lambda: check_02_sb(True, "none", "ldar", True, "none", "ldar")),
                ("pos_str_dmb_ish_ldr", lambda: check_02_sb(False, "dmb_ish", "ldr", False, "dmb_ish", "ldr")),
            ],
            [
                ("mut_plain_str_ldr", lambda: check_02_sb(False, "none", "ldr", False, "none", "ldr")),
                ("mut_rcpc_stlr_ldapr_no_dmb", lambda: check_02_sb(True, "none", "ldapr", True, "none", "ldapr")),
                ("mut_asym_rcsc_rcpc", lambda: check_02_sb(True, "none", "ldar", True, "none", "ldapr")),
                ("mut_str_ldar_no_dmb", lambda: check_02_sb(False, "none", "ldar", False, "none", "ldar")),
                ("mut_stlr_ldr_no_dmb", lambda: check_02_sb(True, "none", "ldr", True, "none", "ldr")),
                ("mut_dmb_ishst_only", lambda: check_02_sb(False, "dmb_ishst", "ldr", False, "dmb_ishst", "ldr")),
                ("mut_dmb_ishld_only", lambda: check_02_sb(False, "dmb_ishld", "ldr", False, "dmb_ishld", "ldr")),
                ("mut_one_sided_dmb", lambda: check_02_sb(True, "dmb_ish", "ldar", False, "none", "ldr")),
            ],
        ),
        (
            "03_noncoherent_dma_head_after_stlr",
            lambda: check_03_noncoherent_dma(**derive_03_args(asts["03_noncoherent_dma_head_after_stlr.litmus"])),
            [],
            [
                ("mut_am3_cvac_before_stlr", lambda: check_03_noncoherent_dma(True, "dsb_oshst", "before", "dsb_oshst")),
                ("mut_missing_desc_cvac", lambda: check_03_noncoherent_dma(False, "dsb_oshst", "after", "dsb_oshst")),
                ("mut_missing_head_cvac", lambda: check_03_noncoherent_dma(True, "dsb_oshst", "none", "dsb_oshst")),
                ("mut_missing_dsb_between", lambda: check_03_noncoherent_dma(True, "none", "after", "dsb_oshst")),
                ("mut_missing_dsb_end", lambda: check_03_noncoherent_dma(True, "dsb_oshst", "after", "none")),
                ("mut_dmb_ishst_mid", lambda: check_03_noncoherent_dma(True, "dmb_ishst", "after", "dsb_oshst")),
                ("mut_dmb_ishst_end", lambda: check_03_noncoherent_dma(True, "dsb_oshst", "after", "dmb_ishst")),
            ],
        ),
        (
            "04_icache_elf_load_sync",
            lambda: check_04_icache(**derive_04_args(asts["04_icache_elf_load_sync.litmus"])),
            [
                ("pos_idc1_with_dsb_ish", lambda: check_04_icache(False, True, True, True, True, True, idc=True)),
            ],
            [
                ("mut_no_dc_cvau", lambda: check_04_icache(False, True, True, True, True, True)),
                ("mut_idc1_no_dsb_ish", lambda: check_04_icache(False, False, True, True, True, True, idc=True)),
                ("mut_no_ic_ivau", lambda: check_04_icache(True, True, False, True, True, True)),
                ("mut_no_dsb_after_cvau", lambda: check_04_icache(True, False, True, True, True, True)),
                ("mut_no_dsb_after_ivau", lambda: check_04_icache(True, True, True, False, True, True)),
                ("mut_no_isb_p0", lambda: check_04_icache(True, True, True, True, False, True)),
                ("mut_no_isb_p1", lambda: check_04_icache(True, True, True, True, True, False)),
            ],
        ),
        (
            "05_bbm_tlbi_dsb_isb",
            lambda: check_05_bbm(**derive_05_args(asts["05_bbm_tlbi_dsb_isb.litmus"])),
            [],
            [
                ("mut_no_break", lambda: check_05_bbm(False, True, True, True, True, True)),
                ("mut_no_dsb_ishst", lambda: check_05_bbm(True, False, True, True, True, True)),
                ("mut_no_tlbi", lambda: check_05_bbm(True, True, False, True, True, True)),
                ("mut_no_dsb_ish", lambda: check_05_bbm(True, True, True, False, True, True)),
                ("mut_no_isb_p0", lambda: check_05_bbm(True, True, True, True, False, True)),
                ("mut_no_isb_p1", lambda: check_05_bbm(True, True, True, True, True, False)),
            ],
        ),
        (
            "06_gicv3_icenabler_rwp_eoir",
            lambda: check_06_gicv3(**derive_06_args(asts["06_gicv3_icenabler_rwp_eoir.litmus"])),
            [
                ("pos_eoimode1_with_dir", lambda: check_06_gicv3(True, 2, "dsb_sy", True, True, eoimode1=True, write_dir=True)),
            ],
            [
                ("mut_w1c_write_zero", lambda: check_06_gicv3(True, 0, "dsb_sy", True, True)),
                ("mut_no_icenabler", lambda: check_06_gicv3(False, 2, "dsb_sy", True, True)),
                ("mut_no_dsb_sy", lambda: check_06_gicv3(True, 2, "none", True, True)),
                ("mut_dmb_sy_only", lambda: check_06_gicv3(True, 2, "dmb_sy", True, True)),
                ("mut_dsb_ish_only", lambda: check_06_gicv3(True, 2, "dsb_ish", True, True)),
                ("mut_no_rwp_poll", lambda: check_06_gicv3(True, 2, "dsb_sy", False, True)),
                ("mut_no_rwp_bit31_mask", lambda: check_06_gicv3(True, 2, "dsb_sy", True, False)),
                ("mut_eoimode1_no_dir", lambda: check_06_gicv3(True, 2, "dsb_sy", True, True, eoimode1=True, write_dir=False)),
                ("mut_eoimode0_dup_dir", lambda: check_06_gicv3(True, 2, "dsb_sy", True, True, eoimode1=False, write_dir=True)),
            ],
        ),
        (
            "07_smmuv3_atc_inv_before_sync",
            lambda: check_07_smmuv3(**derive_07_args(asts["07_smmuv3_atc_inv_before_sync.litmus"])),
            [],
            [
                ("mut_no_atc_inv", lambda: check_07_smmuv3(True, True, True, True, False, True, True, True, False)),
                ("mut_no_sync_after_cfgi", lambda: check_07_smmuv3(True, True, True, False, True, True, True, True, False)),
                ("mut_sync_before_atc_inv", lambda: check_07_smmuv3(True, True, True, True, True, False, True, True, True)),
                ("mut_no_cfgi_ste", lambda: check_07_smmuv3(True, True, False, True, True, True, True, True, False)),
                ("mut_no_dsb_oshst", lambda: check_07_smmuv3(True, False, True, True, True, True, True, True, False)),
                ("mut_enq_sync_no_wait", lambda: check_07_smmuv3(True, True, True, True, True, True, False, True, False)),
                ("mut_no_sync_at_all", lambda: check_07_smmuv3(True, True, True, False, True, False, False, True, False)),
                ("mut_no_cmdq_prod_doorbell", lambda: check_07_smmuv3(True, True, True, True, True, True, True, False, False)),
            ],
        ),
        (
            "08_sgi_dsb_sy_ordering",
            lambda: check_08_sgi(**derive_08_args(asts["08_sgi_dsb_sy_ordering.litmus"])),
            [],
            [
                ("mut_no_dsb_sy", lambda: check_08_sgi("none", 16777217, True, True)),
                ("mut_dmb_ishst_only", lambda: check_08_sgi("dmb_ishst", 16777217, True, True)),
                ("mut_dsb_ishst_only", lambda: check_08_sgi("dsb_ishst", 16777217, True, True)),
                ("mut_dsb_ish_only", lambda: check_08_sgi("dsb_ish", 16777217, True, True)),
            ],
        ),
        (
            "09_mcs_lock_handoff_stlr_ldar",
            lambda: check_09_mcs_lock(**derive_09_args(asts["09_mcs_lock_handoff_stlr_ldar.litmus"])),
            [
                ("pos_stlr_only_p0_dmb_ishld_p1", lambda: check_09_mcs_lock("none", True, False, "dmb_ishld")),
                ("pos_dmb_ishst_p0_ldar_p1", lambda: check_09_mcs_lock("dmb_ishst", False, True, "none")),
            ],
            [
                ("mut_no_producer_order", lambda: check_09_mcs_lock("none", False, True, "dmb_ishld")),
                ("mut_p0_dmb_ishld_only", lambda: check_09_mcs_lock("dmb_ishld", False, True, "dmb_ishld")),
                ("mut_no_consumer_order", lambda: check_09_mcs_lock("dmb_ishst", True, False, "none")),
                ("mut_p1_dmb_ishst_only", lambda: check_09_mcs_lock("dmb_ishst", True, False, "dmb_ishst")),
                ("mut_no_stlr_no_ldar", lambda: check_09_mcs_lock("none", False, False, "none")),
            ],
        ),
        (
            "10_rmode_asid_rollover_tlbi_ipi",
            lambda: check_10_asid_rollover(**derive_10_args(asts["10_rmode_asid_rollover_tlbi_ipi.litmus"])),
            [
                ("pos_dsb_sy_after_tlbi", lambda: check_10_asid_rollover("dsb_ishst", True, 0x0001000000000000, "dsb_sy", 16777217, True, True)),
            ],
            [
                ("mut_no_dsb_ishst", lambda: check_10_asid_rollover("none", True, 0x0001000000000000, "dsb_ish", 16777217, True, True)),
                ("mut_dmb_ishst_before_tlbi", lambda: check_10_asid_rollover("dmb_ishst", True, 0x0001000000000000, "dsb_ish", 16777217, True, True)),
                ("mut_no_tlbi", lambda: check_10_asid_rollover("dsb_ishst", False, 0x0001000000000000, "dsb_ish", 16777217, True, True)),
                ("mut_zero_asid_tlbi", lambda: check_10_asid_rollover("dsb_ishst", True, 0, "dsb_ish", 16777217, True, True)),
                ("mut_no_dsb_ish", lambda: check_10_asid_rollover("dsb_ishst", True, 0x0001000000000000, "none", 16777217, True, True)),
                ("mut_dmb_ish_after_tlbi", lambda: check_10_asid_rollover("dsb_ishst", True, 0x0001000000000000, "dmb_ish", 16777217, True, True)),
                ("mut_no_isb_p1", lambda: check_10_asid_rollover("dsb_ishst", True, 0x0001000000000000, "dsb_ish", 16777217, True, False)),
            ],
        ),
        (
            "11_percpu_slab_mpsc_remote_free",
            lambda: check_11_slab_remote_free(**derive_11_args(asts["11_percpu_slab_mpsc_remote_free.litmus"])),
            [
                ("pos_stlr_only_p1_dmb_ishld_p0", lambda: check_11_slab_remote_free(True, "none", True, False, "dmb_ishld")),
                ("pos_dmb_ishst_p1_ldar_p0", lambda: check_11_slab_remote_free(True, "dmb_ishst", False, True, "none")),
            ],
            [
                ("mut_missing_scrub", lambda: check_11_slab_remote_free(False, "dmb_ishst", True, True, "dmb_ishld")),
                ("mut_no_producer_order", lambda: check_11_slab_remote_free(True, "none", False, True, "dmb_ishld")),
                ("mut_p1_dmb_ishld_only", lambda: check_11_slab_remote_free(True, "dmb_ishld", False, True, "dmb_ishld")),
                ("mut_no_consumer_order", lambda: check_11_slab_remote_free(True, "dmb_ishst", True, False, "none")),
                ("mut_p0_dmb_ishst_only", lambda: check_11_slab_remote_free(True, "dmb_ishst", True, False, "dmb_ishst")),
            ],
        ),
        (
            "12_lazy_fp_owner_cross_core_migrate",
            lambda: check_12_lazy_fp(**derive_12_args(asts["12_lazy_fp_owner_cross_core_migrate.litmus"])),
            [
                ("pos_stlr_only_p0_dmb_ishld_p1", lambda: check_12_lazy_fp("none", True, False, "dmb_ishld", True, True)),
                ("pos_dmb_ishst_p0_ldar_p1", lambda: check_12_lazy_fp("dmb_ishst", False, True, "none", True, True)),
            ],
            [
                ("mut_no_producer_order", lambda: check_12_lazy_fp("none", False, True, "dmb_ishld", True, True)),
                ("mut_p0_dmb_ishld_only", lambda: check_12_lazy_fp("dmb_ishld", False, True, "dmb_ishld", True, True)),
                ("mut_no_consumer_order", lambda: check_12_lazy_fp("dmb_ishst", True, False, "none", True, True)),
                ("mut_p1_dmb_ishst_only", lambda: check_12_lazy_fp("dmb_ishst", True, False, "dmb_ishst", True, True)),
                ("mut_no_isb_after_fpen", lambda: check_12_lazy_fp("dmb_ishst", True, True, "dmb_ishld", True, False)),
                ("mut_no_fpen_enable", lambda: check_12_lazy_fp("dmb_ishst", True, True, "dmb_ishld", False, False)),
            ],
        ),
    ]

    all_ok = True
    total_positives = 0
    total_mutants = 0
    for name, hardened_fn, positives, mutants in suites:
        res = hardened_fn()
        if res["bad_count"] != 0:
            print(f"FAIL hardened {name}: states={res['states']} bad={res['bad_count']} trace={format_trace(res['trace'])}")
            all_ok = False
        else:
            print(f"PASS hardened {name}: states={res['states']} transitions={res['transitions']} forbidden=0")

        for pname, pfn in positives:
            total_positives += 1
            pres = pfn()
            if pres["bad_count"] != 0:
                print(f"FAIL precision {name}/{pname}: expected 0 violations, got {pres['bad_count']} trace={format_trace(pres['trace'])}")
                all_ok = False
            else:
                print(f"PASS precision {name}/{pname}: states={pres['states']} transitions={pres['transitions']} forbidden=0")

        for mname, mfn in mutants:
            total_mutants += 1
            mres = mfn()
            if mres["bad_count"] == 0:
                print(f"FAIL mutant {name}/{mname}: expected violation, got 0 (states={mres['states']})")
                all_ok = False
            else:
                print(f"CAUGHT mutant {name}/{mname}: states={mres['states']} transitions={mres['transitions']} trace={format_trace(mres['trace'])}")

    if not all_ok:
        sys.exit(1)
    ast_caught = run_ast_mutant_regressions()
    print(f"\nSUMMARY: {len(EXPECTED_FILES)}/{len(EXPECTED_FILES)} AST+syntax PASS, {len(suites)}/{len(suites)} hardened PASS, {total_positives}/{total_positives} precision PASS, {total_mutants}/{total_mutants} unit mutants CAUGHT, {ast_caught}/{ast_caught} AST+MPSC mutants CAUGHT")


if __name__ == "__main__":
    main()
