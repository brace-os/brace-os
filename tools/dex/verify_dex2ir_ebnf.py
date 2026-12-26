import os
import re
import sys

OP0 = {"slot"}
OP1 = {
    "neg", "not", "popcount", "clz", "ctz", "bswap", "reverse_bits",
    "abs", "sqrt", "floor", "ceil", "round", "trunc",
    "cast", "cast.wrap", "cast.sat", "cast.round", "cast.try",
    "enum.tag", "load", "slice.len", "slice.ptr",
}
OP2 = {
    "add", "sub", "mul", "div", "rem",
    "add.wrap", "sub.wrap", "mul.wrap", "shl.wrap", "shr.wrap",
    "add.sat", "sub.sat", "mul.sat",
    "checked_add", "checked_sub", "checked_mul",
    "shl", "shr", "rotl", "rotr", "and", "or", "xor", "mul.wide", "clmul", "clmul_hi",
    "copysign", "min", "max", "min_num", "max_num",
    "eq", "ne", "lt", "le", "gt", "ge",
    "get", "addr.elem", "slice.make",
}
OP3 = {"select", "set", "fma"}
EFF_OP0 = {
    "mem.fence_stream",
    "panic.bounds", "panic.overflow", "panic.div_by_zero", "panic.assert",
    "panic.out_of_memory", "panic.stack_overflow", "panic.unwrap",
    "panic.unsupported_cpu", "panic.deadlock", "panic.contract",
}
EFF_OP2 = {
    "store", "check.bounds", "mem.store_stream",
    "mem.prefetch_read_l1", "mem.prefetch_read_l2", "mem.prefetch_read_l3",
    "mem.prefetch_read_nta", "mem.prefetch_write_l1", "mem.prefetch_write_l2",
    "mem.prefetch_write_l3", "mem.prefetch_write_nta",
}
TRAPPING_DEX_FORBIDDEN = {"add", "sub", "mul", "neg", "shl", "shr"}
VALID_FEATURES = {
    "sse42", "avx", "avx2", "fma", "bmi2", "f16c",
    "avx512f", "avx512bw", "avx512vl", "avx512dq", "avx512cd", "avx512vbmi",
    "avx512vbmi2", "avx512vpopcntdq", "avx512bitalg", "avx512fp16", "avx512bf16",
    "neon", "fp16", "dotprod", "bf16", "sve", "sve2",
    "cuda", "pclmul", "pmull",
}
INT_RE = re.compile(r"^(?:0|-?[1-9][0-9]*)$")
VAL_RE = re.compile(r"^%(?:0|[1-9][0-9]*)$")
BLK_RE = re.compile(r"^b(0|[1-9][0-9]*)$")
TID_RE = re.compile(r"^t(0|[1-9][0-9]*)$")
SID_RE = re.compile(r"^s(0|[1-9][0-9]*)$")
DID_RE = re.compile(r"^d(0|[1-9][0-9]*)$")
FNREF_RE = re.compile(r"^@(0|[1-9][0-9]*)(?:\.(?:0|[1-9][0-9]*))*(?:\.u)?$")
HEX_RE = re.compile(r"^0x(?:[0-9a-f]{4}|[0-9a-f]{8}|[0-9a-f]{16})$")
BYTES_RE = re.compile(r"^x(?:[0-9a-f]{2}){1,64}$")
WORD_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.]*$")
STR_PAT = r'"(?:[\x20\x21\x23-\x5b\x5d-\x7e]|\\\\|\\"|\\n|\\t|\\x[0-9a-f]{2})*"'
STR_RE = re.compile(r"^" + STR_PAT + r"$")
PATH_PAT = r"(?:[A-Za-z_][A-Za-z0-9_.]*|" + STR_PAT + r")"
PATH_RE = re.compile(r"^" + PATH_PAT + r"$")
HEADER_RE = re.compile(r'^stave\.ir (0|-?[1-9][0-9]*) (' + STR_PAT + r') (debug|release) (lowered|checked|opt)$')
DECL_RE = re.compile(r"^decl d(0|[1-9][0-9]*) (struct|enum) (" + PATH_PAT + r")$")
SITE_RE = re.compile(r"^site (0|[1-9][0-9]*) (" + STR_PAT + r") (0|[1-9][0-9]*) (0|[1-9][0-9]*) (" + PATH_PAT + r")$")
STATIC_RE = re.compile(r"^static (0|[1-9][0-9]*) (t(?:0|[1-9][0-9]*)) (" + PATH_PAT + r")$")
DATA_RE = re.compile(r"^data (0|[1-9][0-9]*) (0|[1-9][0-9]*) (x(?:[0-9a-f]{2}){1,64})$")
REF_RE = re.compile(r"^ref (0|[1-9][0-9]*) (0|[1-9][0-9]*) (s(?:0|[1-9][0-9]*)|static (?:0|[1-9][0-9]*)) (0|-?[1-9][0-9]*)$")
MAIN_RE = re.compile(r"^main (@(?:0|[1-9][0-9]*)(?:\.(?:0|[1-9][0-9]*))*(?:\.u)?)$")
CELL_RE = re.compile(r"^cell d(0|[1-9][0-9]*)$")
CLAIM_TERM_PAT = r"(?:zero|result|lenresult|p (?:0|[1-9][0-9]*)|lenp (?:0|[1-9][0-9]*))"
CLAIM_RE = re.compile(
    r"^claim (@(?:0|[1-9][0-9]*)(?:\.(?:0|[1-9][0-9]*))*(?:\.u)?) (pre(?: checked)?|post) "
    + CLAIM_TERM_PAT
    + r" <= "
    + CLAIM_TERM_PAT
    + r" (0|-?[1-9][0-9]*)$"
)
FN_HDR_RE = re.compile(
    r"^fn (@(?:0|[1-9][0-9]*)(?:\.(?:0|[1-9][0-9]*))*(?:\.u)?) ("
    + PATH_PAT
    + r")(<[^>]+>)?\(([^)]*)\)(?: -> (t(?:0|[1-9][0-9]*)))?"
    + r"(?: needs\(([^)]*)\))?"
    + r"(?: symbol ("
    + STR_PAT
    + r"))?"
    + r"( variadic)?( known)?( altstack)?( unbuilt)?"
    + r"(?: site (0|[1-9][0-9]*))?"
    + r"( \{)?$"
)
BLK_HDR_RE = re.compile(r"^(b(?:0|[1-9][0-9]*))\(([^)]*)\):$")
TARGET_RE = re.compile(r"^(b(?:0|[1-9][0-9]*))\(([^)]*)\)$")
I128_MIN = -(1 << 127)
I128_MAX = (1 << 127) - 1
HASH_CH = chr(35)


def is_valid_str_lit(tok):
    if not STR_RE.match(tok):
        return False
    inner = tok[1:-1]
    i = 0
    n = len(inner)
    while i < n:
        if inner[i] == "\\":
            if i + 1 >= n:
                return False
            nxt = inner[i + 1]
            if nxt in ("\\", '"', "n", "t"):
                i += 2
                continue
            if nxt == "x":
                if i + 3 >= n:
                    return False
                val = int(inner[i + 2:i + 4], 16)
                if val in (0x09, 0x0A, 0x22, 0x5C) or (0x20 <= val <= 0x7E):
                    return False
                i += 4
                continue
            return False
        i += 1
    return True


def is_valid_path(tok):
    if WORD_RE.match(tok):
        return True
    return is_valid_str_lit(tok)


def is_valid_int_tok(tok):
    if not INT_RE.match(tok):
        return False
    if tok == "-0":
        return False
    val = int(tok, 10)
    return I128_MIN <= val <= I128_MAX


def is_valid_opnd(tok):
    if VAL_RE.match(tok) or is_valid_int_tok(tok) or HEX_RE.match(tok):
        return True
    if SID_RE.match(tok) or FNREF_RE.match(tok) or TID_RE.match(tok):
        return True
    return False


def is_valid_type_key(tokens, known_decls):
    if not tokens:
        return False, []
    head = tokens[0]
    if head == "int":
        return (
            len(tokens) == 3
            and tokens[1] in ("s", "u")
            and tokens[2] in ("8", "16", "32", "64", "size")
        ), []
    if head == "float":
        return len(tokens) == 2 and tokens[1] in ("16", "32", "64", "b16"), []
    if head in ("bool", "char", "str"):
        return len(tokens) == 1, []
    if head == "ref":
        if len(tokens) == 2 and TID_RE.match(tokens[1]):
            return True, [int(tokens[1][1:], 10)]
        if len(tokens) == 3 and tokens[1] == "mut" and TID_RE.match(tokens[2]):
            return True, [int(tokens[2][1:], 10)]
        return False, []
    if head == "ptr":
        if len(tokens) == 3 and tokens[1] in ("const", "mut") and TID_RE.match(tokens[2]):
            return True, [int(tokens[2][1:], 10)]
        return False, []
    if head == "array":
        if len(tokens) == 3 and TID_RE.match(tokens[1]) and is_valid_int_tok(tokens[2]):
            return int(tokens[2], 10) >= 0, [int(tokens[1][1:], 10)]
        return False, []
    if head == "slice":
        if len(tokens) == 2 and TID_RE.match(tokens[1]):
            return True, [int(tokens[1][1:], 10)]
        if len(tokens) == 4 and tokens[2] == "align" and TID_RE.match(tokens[1]) and is_valid_int_tok(tokens[3]):
            al = int(tokens[3], 10)
            return (1 <= al <= 1048576 and (al & (al - 1)) == 0), [int(tokens[1][1:], 10)]
        return False, []
    if head == "tuple":
        refs = []
        for t in tokens[1:]:
            if not TID_RE.match(t):
                return False, []
            refs.append(int(t[1:], 10))
        return True, refs
    if head == "adt":
        if len(tokens) < 2 or not DID_RE.match(tokens[1]):
            return False, []
        if int(tokens[1][1:], 10) not in known_decls:
            return False, []
        refs = []
        for t in tokens[2:]:
            if TID_RE.match(t):
                refs.append(int(t[1:], 10))
            elif not is_valid_int_tok(t):
                return False, []
        return True, refs
    if head == "fntype":
        if "->" not in tokens[1:]:
            return False, []
        arrow = tokens.index("->")
        refs = []
        for t in tokens[1:arrow]:
            if not TID_RE.match(t):
                return False, []
            refs.append(int(t[1:], 10))
        if arrow + 1 >= len(tokens) or not TID_RE.match(tokens[arrow + 1]):
            return False, []
        refs.append(int(tokens[arrow + 1][1:], 10))
        for feat in tokens[arrow + 2:]:
            if feat not in VALID_FEATURES:
                return False, []
        return True, refs
    return False, []


def parse_type_info(key):
    toks = key.split(" ")
    h = toks[0]
    if h == "int" and len(toks) == 3:
        bits = 64 if toks[2] == "size" else int(toks[2], 10)
        return ("int", toks[1] == "s", bits, toks[2])
    if h == "float" and len(toks) == 2:
        return ("float", toks[1])
    if h in ("bool", "char", "str"):
        return (h,)
    if h == "ref":
        if len(toks) == 2:
            return ("ref", False, toks[1])
        return ("ref", True, toks[2])
    if h == "ptr":
        return ("ptr", toks[1] == "mut", toks[2])
    if h == "slice":
        return ("slice", toks[1])
    if h == "array":
        return ("array", toks[1], int(toks[2], 10))
    if h == "fntype":
        arrow = toks.index("->")
        return ("fntype", toks[1:arrow], toks[arrow + 1])
    if h == "tuple":
        return ("tuple", toks[1:])
    if h == "adt":
        return ("adt", toks[1])
    return ("unknown",)


def is_sized_type(tid_tok, types_map):
    tid = int(tid_tok[1:], 10)
    if tid not in types_map:
        return False
    info = parse_type_info(types_map[tid])
    return info[0] not in ("slice", "str", "unknown")


def is_int_type(tid_tok, types_map):
    if tid_tok is None or not TID_RE.match(tid_tok):
        return False
    tid = int(tid_tok[1:], 10)
    if tid not in types_map:
        return False
    return parse_type_info(types_map[tid])[0] == "int"


def is_unsigned_int_type(tid_tok, types_map):
    if not is_int_type(tid_tok, types_map):
        return False
    info = parse_type_info(types_map[int(tid_tok[1:], 10)])
    return not info[1]


def is_bool_type(tid_tok, types_map):
    if tid_tok is None or not TID_RE.match(tid_tok):
        return False
    tid = int(tid_tok[1:], 10)
    if tid not in types_map:
        return False
    return parse_type_info(types_map[tid])[0] == "bool"


def is_usize_type(tid_tok, types_map):
    if not is_int_type(tid_tok, types_map):
        return False
    info = parse_type_info(types_map[int(tid_tok[1:], 10)])
    return (not info[1]) and info[3] == "size"


def ptr_parts(tid_tok, types_map):
    if tid_tok is None or not TID_RE.match(tid_tok):
        return None
    tid = int(tid_tok[1:], 10)
    if tid not in types_map:
        return None
    info = parse_type_info(types_map[tid])
    if info[0] in ("ref", "ptr"):
        inner_tok = info[2]
        inner_info = parse_type_info(types_map[int(inner_tok[1:], 10)])
        is_fat = inner_info[0] in ("slice", "str")
        return (info[0] == "ptr", info[1], inner_tok, inner_info, is_fat)
    return None


def parse_target_list(rest_tokens, errors, lineno):
    joined = " ".join(rest_tokens)
    targets = []
    pos = 0
    n = len(joined)
    while pos < n:
        while pos < n and joined[pos] == " ":
            pos += 1
        if pos >= n:
            break
        rp = joined.find(")", pos)
        if rp == -1:
            errors.append(f"line {lineno}: malformed target '{joined[pos:]}'")
            return []
        chunk = joined[pos:rp + 1]
        m = TARGET_RE.match(chunk)
        if not m:
            errors.append(f"line {lineno}: invalid target syntax '{chunk}'")
            return []
        blk = m.group(1)
        raw_args = m.group(2).strip()
        if raw_args == "":
            args = []
        else:
            args = [a.strip() for a in raw_args.split(",")]
            for a in args:
                if not is_valid_opnd(a):
                    errors.append(f"line {lineno}: invalid target operand '{a}'")
        targets.append((blk, args))
        pos = rp + 1
    return targets


def parse_switch_targets(tokens, errors, lineno):
    cases = []
    default_tgt = None
    for tok in tokens:
        if ":" not in tok:
            errors.append(f"line {lineno}: invalid switch case '{tok}'")
            return cases, default_tgt
        lhs, rhs = tok.split(":", 1)
        m = TARGET_RE.match(rhs)
        if not m:
            errors.append(f"line {lineno}: invalid switch target '{rhs}'")
            return cases, default_tgt
        blk = m.group(1)
        raw_args = m.group(2).strip()
        args = [] if raw_args == "" else [a.strip() for a in raw_args.split(",")]
        for a in args:
            if not is_valid_opnd(a):
                errors.append(f"line {lineno}: invalid switch target operand '{a}'")
        if lhs == "_":
            if default_tgt is not None:
                errors.append(f"line {lineno}: duplicate default switch arm")
            default_tgt = (blk, args)
        elif is_valid_int_tok(lhs):
            cases.append((lhs, blk, args))
        else:
            errors.append(f"line {lineno}: invalid switch case key '{lhs}'")
    if default_tgt is None:
        errors.append(f"line {lineno}: switch missing default '_:' arm")
    return cases, default_tgt


def fn_id_sort_key(fn_id):
    body = fn_id[1:]
    is_u = 1 if body.endswith(".u") else 0
    if is_u:
        body = body[:-2]
    nums = tuple(int(p, 10) for p in body.split("."))
    return (nums, is_u)


def check_operand_vals(opnds, defined_vals, errors, lineno):
    for op in opnds:
        if VAL_RE.match(op) and op not in defined_vals:
            errors.append(f"line {lineno}: undefined value '{op}'")


def check_type_matches(opnd, expected_tid, val_types, types_map, errors, lineno, ctx):
    if VAL_RE.match(opnd):
        actual = val_types.get(opnd)
        if actual is not None and actual != expected_tid:
            errors.append(f"line {lineno}: {ctx} type mismatch for {opnd}: got {actual}, expected {expected_tid}")
    elif is_valid_int_tok(opnd):
        if not is_int_type(expected_tid, types_map) and not is_bool_type(expected_tid, types_map):
            errors.append(f"line {lineno}: {ctx} int constant incompatible with {expected_tid}")


def reachable_without_edge(edges, start, target, blocked_src, blocked_dst):
    visited = set()
    stack = [start]
    while stack:
        cur = stack.pop()
        if cur == target:
            return True
        if cur in visited:
            continue
        visited.add(cur)
        blocked_once = False
        for nxt in edges.get(cur, []):
            if not blocked_once and cur == blocked_src and nxt == blocked_dst:
                blocked_once = True
                continue
            if nxt not in visited:
                stack.append(nxt)
    return False


def compute_dominators(blocks, edges):
    all_names = [b["name"] for b in blocks]
    preds = {n: [] for n in all_names}
    for u in all_names:
        for v in edges.get(u, []):
            if v in preds:
                preds[v].append(u)
    dom = {}
    for n in all_names:
        if n == "b0":
            dom[n] = {"b0"}
        else:
            dom[n] = set(all_names)
    changed = True
    while changed:
        changed = False
        for n in all_names:
            if n == "b0":
                continue
            if not preds[n]:
                new_dom = {n}
            else:
                inter = None
                for p in preds[n]:
                    if inter is None:
                        inter = set(dom[p])
                    else:
                        inter &= dom[p]
                new_dom = (inter if inter is not None else set()) | {n}
            if new_dom != dom[n]:
                dom[n] = new_dom
                changed = True
    return dom


def validate_module(text, enforce_dex_policies=True, enforce_canonical_types=True):
    errors = []
    if not text.endswith("\n"):
        errors.append("module must end with newline")
        return errors
    if "\r" in text:
        errors.append("carriage return is a lexical error")
    lines = text.split("\n")[:-1]
    if not lines:
        errors.append("empty module")
        return errors

    section = 0
    level = "lowered"
    decls = {}
    types = {}
    seen_type_keys = {}
    type_refs = {}
    shapes = {}
    strs = set()
    sites = {}
    statics = {}
    main_fn = None
    cell_decl = None
    fn_headers = {}
    fn_header_order = []
    fn_bodies = []
    fn_claims = {}

    idx = 0
    total = len(lines)

    while idx < total:
        line = lines[idx]
        lineno = idx + 1
        if line == "":
            errors.append(f"line {lineno}: blank line forbidden in canonical output")
            idx += 1
            continue
        if line.lstrip().startswith(HASH_CH):
            errors.append(f"line {lineno}: comment forbidden in canonical output")
            idx += 1
            continue
        if line.endswith(" ") or line.endswith("\t"):
            errors.append(f"line {lineno}: trailing whitespace forbidden")

        if idx == 0:
            hm = HEADER_RE.match(line)
            if not hm:
                errors.append(f"line {lineno}: invalid header '{line}'")
            else:
                ver = int(hm.group(1), 10)
                target_str = hm.group(2)
                mode = hm.group(3)
                level = hm.group(4)
                if ver != 4:
                    errors.append(f"line {lineno}: header version must be 4, got {ver}")
                if not is_valid_str_lit(target_str) or target_str == '""':
                    errors.append(f"line {lineno}: invalid/empty target string {target_str}")
                if level == "opt" and mode != "release":
                    errors.append(f"line {lineno}: opt level requires release mode")
            section = 1
            idx += 1
            continue

        if line.startswith("decl "):
            if section > 2:
                errors.append(f"line {lineno}: decl out of section order")
            section = 2
            dm = DECL_RE.match(line)
            if not dm:
                errors.append(f"line {lineno}: invalid decl line")
            else:
                did = int(dm.group(1), 10)
                dpath = dm.group(3)
                if did != len(decls):
                    errors.append(f"line {lineno}: non-dense decl id d{did}, expected d{len(decls)}")
                if not is_valid_path(dpath):
                    errors.append(f"line {lineno}: invalid decl path '{dpath}'")
                if did in decls:
                    errors.append(f"line {lineno}: duplicate decl d{did}")
                decls[did] = dm.group(2)
            idx += 1
            continue

        if line.startswith("type "):
            if section > 3:
                errors.append(f"line {lineno}: type out of section order")
            section = 3
            toks = line.split(" ")
            if len(toks) < 3 or not TID_RE.match(toks[1]):
                errors.append(f"line {lineno}: invalid type line")
            else:
                tid = int(toks[1][1:], 10)
                expected = len(types)
                if tid != expected:
                    errors.append(f"line {lineno}: non-dense type id t{tid}, expected t{expected}")
                ok, refs = is_valid_type_key(toks[2:], decls)
                key_str = " ".join(toks[2:])
                if not ok:
                    errors.append(f"line {lineno}: invalid type key '{key_str}'")
                if key_str in seen_type_keys:
                    errors.append(f"line {lineno}: duplicate type key '{key_str}'")
                else:
                    seen_type_keys[key_str] = tid
                types[tid] = key_str
                type_refs[tid] = refs
            idx += 1
            continue

        if line.startswith("shape "):
            if section > 4:
                errors.append(f"line {lineno}: shape out of section order")
            section = 4
            toks = line.split(" ")
            if len(toks) < 3 or not TID_RE.match(toks[1]) or toks[2] not in ("struct", "enum"):
                errors.append(f"line {lineno}: invalid shape line")
            else:
                tid = int(toks[1][1:], 10)
                if tid not in types:
                    errors.append(f"line {lineno}: shape references unknown type t{tid}")
                refs = []
                for tok in toks[3:]:
                    if tok == "|" and toks[2] == "enum":
                        continue
                    if TID_RE.match(tok):
                        refs.append(int(tok[1:], 10))
                    else:
                        errors.append(f"line {lineno}: invalid shape token '{tok}'")
                shapes[tid] = (toks[2], refs)
            idx += 1
            continue

        if line.startswith("str "):
            if section > 5:
                errors.append(f"line {lineno}: str out of section order")
            section = 5
            parts = line.split(" ", 2)
            if len(parts) != 3 or not SID_RE.match(parts[1]) or not is_valid_str_lit(parts[2]):
                errors.append(f"line {lineno}: invalid str line")
            else:
                sid = int(parts[1][1:], 10)
                if sid != len(strs):
                    errors.append(f"line {lineno}: non-dense str id s{sid}")
                strs.add(sid)
            idx += 1
            continue

        if line.startswith("site "):
            if section > 6:
                errors.append(f"line {lineno}: site out of section order")
            section = 6
            sm = SITE_RE.match(line)
            if not sm:
                errors.append(f"line {lineno}: invalid site line")
            else:
                row = int(sm.group(1), 10)
                if row != len(sites):
                    errors.append(f"line {lineno}: non-dense site row {row}, expected {len(sites)}")
                if not is_valid_str_lit(sm.group(2)) or not is_valid_path(sm.group(5)):
                    errors.append(f"line {lineno}: invalid site string or path")
                sites[row] = sm.group(5)
            idx += 1
            continue

        if line.startswith("static "):
            if section > 7:
                errors.append(f"line {lineno}: static out of section order")
            section = 7
            stm = STATIC_RE.match(line)
            if not stm:
                errors.append(f"line {lineno}: invalid static line")
            else:
                si = int(stm.group(1), 10)
                stid = int(stm.group(2)[1:], 10)
                if si != len(statics):
                    errors.append(f"line {lineno}: non-dense static id {si}")
                if stid not in types:
                    errors.append(f"line {lineno}: unknown static type t{stid}")
                if not is_valid_path(stm.group(3)):
                    errors.append(f"line {lineno}: invalid static path '{stm.group(3)}'")
                statics[si] = stm.group(2)
            idx += 1
            continue

        if line.startswith("data "):
            if section != 7:
                errors.append(f"line {lineno}: data out of static section")
            dm = DATA_RE.match(line)
            if not dm:
                errors.append(f"line {lineno}: invalid data line")
            else:
                si = int(dm.group(1), 10)
                if si not in statics:
                    errors.append(f"line {lineno}: data references unknown static {si}")
            idx += 1
            continue

        if line.startswith("ref "):
            if section != 7:
                errors.append(f"line {lineno}: ref out of static section")
            rm = REF_RE.match(line)
            if not rm:
                errors.append(f"line {lineno}: invalid ref line")
            else:
                si = int(rm.group(1), 10)
                if si not in statics:
                    errors.append(f"line {lineno}: ref references unknown static {si}")
            idx += 1
            continue

        if line.startswith("main "):
            if section > 8 or main_fn is not None:
                errors.append(f"line {lineno}: invalid or duplicate main line")
            section = 8
            mm = MAIN_RE.match(line)
            if not mm:
                errors.append(f"line {lineno}: invalid main line")
            else:
                main_fn = mm.group(1)
            idx += 1
            continue

        if line.startswith("cell "):
            if section > 8 or cell_decl is not None:
                errors.append(f"line {lineno}: invalid or duplicate cell line")
            section = 8
            cm = CELL_RE.match(line)
            if not cm:
                errors.append(f"line {lineno}: invalid cell line")
            else:
                cd = int(cm.group(1), 10)
                if cd not in decls:
                    errors.append(f"line {lineno}: cell references unknown decl d{cd}")
                cell_decl = cd
            idx += 1
            continue

        if line.startswith("claim "):
            if section != 10:
                errors.append(f"line {lineno}: claim outside fn section")
            if level == "lowered":
                errors.append(f"line {lineno}: claim lines forbidden at lowered level")
            clm = CLAIM_RE.match(line)
            if not clm:
                errors.append(f"line {lineno}: invalid claim line")
            else:
                cfn = clm.group(1)
                if cfn not in fn_headers:
                    errors.append(f"line {lineno}: claim references unknown fn {cfn}")
                else:
                    fn_claims.setdefault(cfn, []).append(line)
            idx += 1
            continue

        if line.startswith("fn "):
            section = 10
            fm = FN_HDR_RE.match(line)
            if not fm:
                errors.append(f"line {lineno}: invalid fn header '{line}'")
                idx += 1
                continue
            fn_id = fm.group(1)
            fn_name = fm.group(2)
            gen_args = fm.group(3)
            raw_params = fm.group(4).strip()
            ret_tid = fm.group(5)
            raw_needs = fm.group(6)
            sym_tok = fm.group(7)
            site_tok = fm.group(12)
            has_body = fm.group(13) is not None

            if not is_valid_path(fn_name):
                errors.append(f"line {lineno}: invalid fn path '{fn_name}'")
            if gen_args is not None:
                for ga in [x.strip() for x in gen_args[1:-1].split(",")]:
                    if not (TID_RE.match(ga) or is_valid_int_tok(ga)):
                        errors.append(f"line {lineno}: invalid generic arg '{ga}'")
                    elif TID_RE.match(ga) and int(ga[1:], 10) not in types:
                        errors.append(f"line {lineno}: unknown generic arg type '{ga}'")
            if raw_needs is not None:
                for ft in [x.strip() for x in raw_needs.split(",")]:
                    if ft not in VALID_FEATURES:
                        errors.append(f"line {lineno}: unknown feature '{ft}'")
            if sym_tok is not None and not is_valid_str_lit(sym_tok):
                errors.append(f"line {lineno}: invalid symbol string '{sym_tok}'")

            param_tids = [] if raw_params == "" else [p.strip() for p in raw_params.split(",")]
            for pt in param_tids:
                if not TID_RE.match(pt) or int(pt[1:], 10) not in types:
                    errors.append(f"line {lineno}: unknown param type '{pt}'")
                elif not is_sized_type(pt, types):
                    errors.append(f"line {lineno}: unsized param type '{pt}'")
            if ret_tid is not None:
                if int(ret_tid[1:], 10) not in types:
                    errors.append(f"line {lineno}: unknown return type '{ret_tid}'")
                elif not is_sized_type(ret_tid, types):
                    errors.append(f"line {lineno}: unsized return type '{ret_tid}'")
            if site_tok is not None and int(site_tok, 10) not in sites:
                errors.append(f"line {lineno}: unknown site row {site_tok}")
            if fn_id in fn_headers:
                errors.append(f"line {lineno}: duplicate fn id {fn_id}")
            if fn_header_order and fn_id_sort_key(fn_id) <= fn_id_sort_key(fn_header_order[-1]):
                errors.append(f"line {lineno}: fn id {fn_id} out of ascending order")
            fn_header_order.append(fn_id)
            fn_headers[fn_id] = (fn_name, param_tids, ret_tid, lineno, has_body)
            idx += 1

            if not has_body:
                continue

            blocks = []
            block_order = []
            cur_block = None
            saw_close_brace = False
            while idx < total:
                bline = lines[idx]
                blno = idx + 1
                if bline == "":
                    errors.append(f"line {blno}: blank line forbidden in canonical output")
                    idx += 1
                    continue
                if bline.lstrip().startswith(HASH_CH):
                    errors.append(f"line {blno}: comment forbidden in canonical output")
                    idx += 1
                    continue
                if bline.endswith(" ") or bline.endswith("\t"):
                    errors.append(f"line {blno}: trailing whitespace forbidden")
                if bline == "}":
                    if cur_block is not None:
                        if cur_block["term"] is None:
                            errors.append(f"line {blno}: block {cur_block['name']} missing terminator before '}}'")
                        blocks.append(cur_block)
                    saw_close_brace = True
                    idx += 1
                    break
                bm = BLK_HDR_RE.match(bline)
                if bm:
                    if cur_block is not None:
                        if cur_block["term"] is None:
                            errors.append(f"line {blno}: block {cur_block['name']} missing terminator")
                        blocks.append(cur_block)
                    bname = bm.group(1)
                    rp = bm.group(2).strip()
                    bparams = []
                    if rp != "":
                        for item in rp.split(","):
                            item = item.strip()
                            if ": " not in item:
                                errors.append(f"line {blno}: invalid block param '{item}'")
                                continue
                            pv, pt = [x.strip() for x in item.split(":", 1)]
                            if not VAL_RE.match(pv) or not TID_RE.match(pt):
                                errors.append(f"line {blno}: invalid block param '{item}'")
                            elif int(pt[1:], 10) not in types:
                                errors.append(f"line {blno}: unknown block param type '{pt}'")
                            elif not is_sized_type(pt, types):
                                errors.append(f"line {blno}: unsized block param type '{pt}'")
                            bparams.append((pv, pt))
                    cur_block = {
                        "name": bname,
                        "lineno": blno,
                        "params": bparams,
                        "insts": [],
                        "term": None,
                    }
                    block_order.append(bname)
                    idx += 1
                    continue
                if not bline.startswith("  ") or bline.startswith("   "):
                    errors.append(f"line {blno}: instruction/terminator must start with exactly two spaces")
                if cur_block is None:
                    errors.append(f"line {blno}: instruction outside block")
                    idx += 1
                    continue
                if cur_block["term"] is not None:
                    errors.append(f"line {blno}: instruction after terminator in {cur_block['name']}")
                content = bline.strip()
                if "  " in content:
                    errors.append(f"line {blno}: multiple consecutive spaces in canonical line")
                toks = content.split(" ")
                if toks[0] in ("br", "cbr", "switch", "ret", "unreachable"):
                    cur_block["term"] = (blno, toks)
                else:
                    cur_block["insts"].append((blno, toks))
                idx += 1
            if not saw_close_brace:
                if cur_block is not None:
                    if cur_block["term"] is None:
                        errors.append(f"line {total}: block {cur_block['name']} missing terminator at EOF")
                    blocks.append(cur_block)
                errors.append(f"line {lineno}: fn {fn_id} missing closing '}}'")
            fn_bodies.append((fn_id, fn_name, param_tids, ret_tid, lineno, blocks, block_order))
            continue

        errors.append(f"line {lineno}: unexpected line '{line}'")
        idx += 1

    if main_fn is not None and main_fn not in fn_headers:
        errors.append(f"main references unknown fn {main_fn}")

    for tid, refs in type_refs.items():
        for ref in refs:
            if ref not in types:
                errors.append(f"type t{tid} references missing type t{ref}")

    visiting = set()
    visited = set()

    def dfs_type(t):
        if t in visiting:
            errors.append(f"type t{t} participates in a cycle")
            return
        if t in visited or t not in type_refs:
            return
        visiting.add(t)
        for r in type_refs[t]:
            dfs_type(r)
        visiting.remove(t)
        visited.add(t)

    for tid in types:
        dfs_type(tid)

    used_tids = set()
    for fn_id, fn_info in fn_headers.items():
        for pt in fn_info[1]:
            if TID_RE.match(pt):
                used_tids.add(int(pt[1:], 10))
        if fn_info[2] is not None and TID_RE.match(fn_info[2]):
            used_tids.add(int(fn_info[2][1:], 10))
    for st in statics.values():
        if TID_RE.match(st):
            used_tids.add(int(st[1:], 10))
    for tid, (_, srefs) in shapes.items():
        used_tids.add(tid)
        for sr in srefs:
            used_tids.add(sr)
    for _, _, _, _, _, blocks, _ in fn_bodies:
        for b in blocks:
            for _, pt in b["params"]:
                if TID_RE.match(pt):
                    used_tids.add(int(pt[1:], 10))
            for _, toks in b["insts"]:
                work = toks[:-1] if len(toks) >= 2 and toks[-1].startswith("!") else toks
                if len(work) >= 4 and work[1] == "=" and TID_RE.match(work[3]):
                    used_tids.add(int(work[3][1:], 10))

    closure = set()
    stack_t = list(used_tids)
    while stack_t:
        ct = stack_t.pop()
        if ct in closure or ct not in types:
            continue
        closure.add(ct)
        for r in type_refs.get(ct, []):
            if r not in closure:
                stack_t.append(r)
    if enforce_canonical_types:
        for tid in types:
            if tid not in closure:
                errors.append(f"type t{tid} ('{types[tid]}') is unused in module")

    for fn_id, fn_name, param_tids, ret_tid, fn_lineno, blocks, block_order in fn_bodies:
        if not blocks:
            errors.append(f"line {fn_lineno}: fn {fn_id} has empty body")
            continue
        if blocks[0]["name"] != "b0":
            errors.append(f"line {blocks[0]['lineno']}: body must begin with b0, got {blocks[0]['name']}")
        b0_param_types = [pt for _, pt in blocks[0]["params"]]
        if b0_param_types != param_tids:
            errors.append(
                f"line {blocks[0]['lineno']}: b0 params {b0_param_types} do not match fn signature {param_tids}"
            )

        blk_map = {}
        for bi, b in enumerate(blocks):
            if b["name"] in blk_map:
                errors.append(f"line {b['lineno']}: duplicate block {b['name']}")
            blk_map[b["name"]] = b
            if b["name"] != f"b{bi}":
                errors.append(f"line {b['lineno']}: non-dense block id {b['name']}, expected b{bi}")

        defined_vals = set()
        val_types = {}
        val_defs = {}
        expected_vid = 0
        for b in blocks:
            bname = b["name"]
            for pv, pt in b["params"]:
                if pv in defined_vals:
                    errors.append(f"line {b['lineno']}: duplicate value {pv}")
                if pv != f"%{expected_vid}":
                    errors.append(f"line {b['lineno']}: non-dense value id {pv}, expected %{expected_vid}")
                expected_vid += 1
                defined_vals.add(pv)
                val_types[pv] = pt
                val_defs[pv] = (bname, -1, pt, "param", [])
            for ipos, (lno, toks) in enumerate(b["insts"]):
                work = toks[:-1] if len(toks) >= 2 and toks[-1].startswith("!") else toks
                if len(work) >= 4 and work[1] == "=" and VAL_RE.match(work[0]):
                    dst = work[0]
                    if dst in defined_vals:
                        errors.append(f"line {lno}: duplicate value {dst}")
                    if dst != f"%{expected_vid}":
                        errors.append(f"line {lno}: non-dense value id {dst}, expected %{expected_vid}")
                    expected_vid += 1
                    defined_vals.add(dst)
                    val_types[dst] = work[3]
                    val_defs[dst] = (bname, ipos, work[3], work[2], work[4:])

        edges = {b["name"]: [] for b in blocks}
        b_index = {b["name"]: i for i, b in enumerate(blocks)}
        back_edge_sources = set()
        term_info = {}

        for b in blocks:
            bname = b["name"]
            if b["term"] is None:
                continue
            tlno, ttoks = b["term"]
            top = ttoks[0]
            if top == "br":
                targs = parse_target_list(ttoks[1:], errors, tlno)
                if len(targs) != 1:
                    errors.append(f"line {tlno}: br expects 1 target")
                else:
                    tgt, args = targs[0]
                    term_info[bname] = ("br", None, targs)
                    if tgt in blk_map:
                        edges[bname].append(tgt)
                        if b_index[tgt] <= b_index[bname]:
                            back_edge_sources.add(bname)
            elif top == "cbr":
                if len(ttoks) < 3 or not is_valid_opnd(ttoks[1]):
                    errors.append(f"line {tlno}: cbr expects condition operand")
                targs = parse_target_list(ttoks[2:], errors, tlno)
                if len(targs) != 2:
                    errors.append(f"line {tlno}: cbr expects 2 targets")
                else:
                    cond = ttoks[1]
                    term_info[bname] = ("cbr", cond, targs)
                    for tgt, args in targs:
                        if tgt in blk_map:
                            edges[bname].append(tgt)
                            if b_index[tgt] <= b_index[bname]:
                                back_edge_sources.add(bname)
            elif top == "switch":
                if len(ttoks) < 3 or not is_valid_opnd(ttoks[1]):
                    errors.append(f"line {tlno}: switch expects scrutinee operand")
                cases, default_tgt = parse_switch_targets(ttoks[2:], errors, tlno)
                targs = [(blk, args) for _, blk, args in cases]
                if default_tgt is not None:
                    targs.append(default_tgt)
                term_info[bname] = ("switch", ttoks[1], targs)
                for tgt, args in targs:
                    if tgt in blk_map:
                        edges[bname].append(tgt)
                        if b_index[tgt] <= b_index[bname]:
                            back_edge_sources.add(bname)

        dom = compute_dominators(blocks, edges)

        def val_dominates(opnd, use_blk, use_pos):
            if not VAL_RE.match(opnd):
                return True
            info = val_defs.get(opnd)
            if info is None:
                return False
            def_blk, def_pos, _, _, _ = info
            if def_blk == use_blk:
                return def_pos < use_pos
            return def_blk in dom.get(use_blk, set())

        def check_val_dom(opnds, use_blk, use_pos, lno):
            for op in opnds:
                if VAL_RE.match(op):
                    if op not in defined_vals:
                        errors.append(f"line {lno}: undefined value '{op}'")
                    elif not val_dominates(op, use_blk, use_pos):
                        errors.append(f"line {lno}: value '{op}' used before dominating definition")

        seen_non_slot_b0 = False
        bounds_checks = []
        safepoint_blocks = set()
        slice_len_src = {}
        slice_ptr_src = {}

        for b in blocks:
            bname = b["name"]
            for ipos, (lno, toks) in enumerate(b["insts"]):
                work = list(toks)
                if len(work) >= 2 and work[-1].startswith("!"):
                    row_s = work[-1][1:]
                    if not INT_RE.match(row_s) or int(row_s, 10) not in sites:
                        errors.append(f"line {lno}: invalid site annotation '{work[-1]}'")
                    work = work[:-1]
                if len(work) >= 3 and work[1] == "=":
                    dst = work[0]
                    op = work[2]
                    if len(work) < 4 or not TID_RE.match(work[3]) or int(work[3][1:], 10) not in types:
                        continue
                    rt = work[3]
                    opnds = work[4:]
                    if op == "slice.len" and len(opnds) == 1:
                        slice_len_src[dst] = opnds[0]
                    elif op == "slice.ptr" and len(opnds) == 1:
                        slice_ptr_src[dst] = opnds[0]
                else:
                    if len(work) >= 2 and work[0] == "check.bounds" and len(work[2:]) == 2:
                        bounds_checks.append((bname, ipos, work[2], work[3]))

        for b in blocks:
            bname = b["name"]
            for ipos, (lno, toks) in enumerate(b["insts"]):
                work = list(toks)
                if len(work) >= 2 and work[-1].startswith("!"):
                    work = work[:-1]

                if len(work) >= 3 and work[1] == "=":
                    dst = work[0]
                    op = work[2]
                    if not VAL_RE.match(dst):
                        errors.append(f"line {lno}: invalid result value '{dst}'")
                    if len(work) < 4 or not TID_RE.match(work[3]) or int(work[3][1:], 10) not in types:
                        errors.append(f"line {lno}: missing/invalid result type in '{' '.join(work)}'")
                        continue
                    res_tid = work[3]
                    if not is_sized_type(res_tid, types):
                        errors.append(f"line {lno}: unsized result type '{res_tid}'")
                    opnds = work[4:]

                    if op == "slot":
                        if bname != "b0" or seen_non_slot_b0:
                            errors.append(f"line {lno}: slot instruction must strictly prefix b0")
                        if len(opnds) != 0:
                            errors.append(f"line {lno}: slot takes no operands")
                        pp = ptr_parts(res_tid, types)
                        if pp is None or pp[0] or (not pp[1]) or (not is_sized_type(pp[2], types)):
                            errors.append(f"line {lno}: slot result must be ref mut <sized>, got {res_tid}")
                    else:
                        if bname == "b0":
                            seen_non_slot_b0 = True

                    if op in OP0:
                        pass
                    elif op in OP1:
                        if len(opnds) != 1 or not is_valid_opnd(opnds[0]):
                            errors.append(f"line {lno}: {op} expects 1 operand")
                    elif op in OP2:
                        if len(opnds) != 2 or not all(is_valid_opnd(x) for x in opnds):
                            errors.append(f"line {lno}: {op} expects 2 operands")
                    elif op in OP3:
                        if len(opnds) != 3 or not all(is_valid_opnd(x) for x in opnds):
                            errors.append(f"line {lno}: {op} expects 3 operands")
                    elif op == "call":
                        if len(opnds) < 1 or not FNREF_RE.match(opnds[0]):
                            errors.append(f"line {lno}: call expects fn ref callee")
                        elif opnds[0] not in fn_headers:
                            errors.append(f"line {lno}: unknown callee {opnds[0]}")
                        else:
                            _, cparams, cret, _, _ = fn_headers[opnds[0]]
                            cargs = opnds[1:]
                            if cret is None:
                                errors.append(f"line {lno}: void fn {opnds[0]} called as value")
                            elif cret != res_tid:
                                errors.append(f"line {lno}: call return type mismatch ({res_tid} vs {cret})")
                            if len(cargs) != len(cparams):
                                errors.append(f"line {lno}: call arity mismatch ({len(cargs)} vs {len(cparams)})")
                            else:
                                for ca, cp in zip(cargs, cparams):
                                    check_type_matches(ca, cp, val_types, types, errors, lno, "call arg")
                        check_val_dom(opnds[1:], bname, ipos, lno)
                    elif op == "call.ind":
                        if len(opnds) < 1 or not is_valid_opnd(opnds[0]):
                            errors.append(f"line {lno}: call.ind expects fn value")
                        else:
                            fv_ty = val_types.get(opnds[0])
                            if fv_ty is None:
                                errors.append(f"line {lno}: call.ind expects typed fn value")
                            else:
                                finfo = parse_type_info(types[int(fv_ty[1:], 10)])
                                if finfo[0] != "fntype":
                                    errors.append(f"line {lno}: call.ind callee {opnds[0]} is not fntype")
                                else:
                                    cparams, cret = finfo[1], finfo[2]
                                    cargs = opnds[1:]
                                    if cret != res_tid:
                                        errors.append(f"line {lno}: call.ind return type mismatch ({res_tid} vs {cret})")
                                    if len(cargs) != len(cparams):
                                        errors.append(f"line {lno}: call.ind arity mismatch ({len(cargs)} vs {len(cparams)})")
                                    else:
                                        for ca, cp in zip(cargs, cparams):
                                            check_type_matches(ca, cp, val_types, types, errors, lno, "call.ind arg")
                        check_val_dom(opnds, bname, ipos, lno)
                    else:
                        errors.append(f"line {lno}: unknown value opcode '{op}'")

                    if op not in ("call", "call.ind"):
                        check_val_dom(opnds, bname, ipos, lno)

                    if op == "load" and len(opnds) == 1:
                        pt = val_types.get(opnds[0])
                        pp = ptr_parts(pt, types)
                        if pp is None or pp[4]:
                            errors.append(f"line {lno}: load expects thin pointer operand")
                        elif pp[2] != res_tid:
                            errors.append(f"line {lno}: load result type {res_tid} mismatches pointee {pp[2]}")

                    if op == "slice.len" and len(opnds) == 1:
                        if not is_usize_type(res_tid, types):
                            errors.append(f"line {lno}: slice.len result must be int u size")
                        st = val_types.get(opnds[0])
                        pp = ptr_parts(st, types)
                        if pp is None or not pp[4]:
                            errors.append(f"line {lno}: slice.len requires fat pointer (ref/ptr to slice/str)")

                    if op == "slice.ptr" and len(opnds) == 1:
                        st = val_types.get(opnds[0])
                        spp = ptr_parts(st, types)
                        dpp = ptr_parts(res_tid, types)
                        if spp is None or not spp[4]:
                            errors.append(f"line {lno}: slice.ptr requires fat pointer (ref/ptr to slice/str)")
                        elif dpp is None or (not dpp[0]) or dpp[4]:
                            errors.append(f"line {lno}: slice.ptr result must be thin ptr")
                        else:
                            elem_ok = spp[3][0] == "slice" and dpp[2] == spp[3][1]
                            if not elem_ok and spp[3][0] == "str":
                                elem_ok = parse_type_info(types[int(dpp[2][1:], 10)]) == ("int", False, 8, "8")
                            if not elem_ok:
                                errors.append(f"line {lno}: slice.ptr element type mismatch")
                            if dpp[1] and not spp[1]:
                                errors.append(f"line {lno}: mutable pointer from shared slice")

                    if op == "addr.elem" and len(opnds) == 2:
                        pt = val_types.get(opnds[0])
                        spp = ptr_parts(pt, types)
                        dpp = ptr_parts(res_tid, types)
                        if spp is None or spp[4]:
                            errors.append(f"line {lno}: addr.elem expects thin pointer base")
                        elif dpp is None or dpp[4] or dpp[2] != spp[2]:
                            errors.append(f"line {lno}: addr.elem result pointer element mismatch")
                        elif dpp[1] and not spp[1]:
                            errors.append(f"line {lno}: mutable pointer from shared base")

                    if op in ("shl.wrap", "shr.wrap", "shl", "shr") and len(opnds) == 2:
                        if not is_int_type(res_tid, types):
                            errors.append(f"line {lno}: {op} result type must be int, got {res_tid}")
                        check_type_matches(opnds[0], res_tid, val_types, types, errors, lno, op)
                        check_type_matches(opnds[1], res_tid, val_types, types, errors, lno, op)

                    if op in ("add.wrap", "sub.wrap", "mul.wrap", "div", "rem") and len(opnds) == 2:
                        if not is_int_type(res_tid, types):
                            errors.append(f"line {lno}: {op} result type must be int, got {res_tid}")
                        check_type_matches(opnds[0], res_tid, val_types, types, errors, lno, op)
                        check_type_matches(opnds[1], res_tid, val_types, types, errors, lno, op)

                    if op in ("eq", "ne", "lt", "le", "gt", "ge") and len(opnds) == 2:
                        if not is_bool_type(res_tid, types):
                            errors.append(f"line {lno}: {op} result type must be bool, got {res_tid}")
                        t0 = val_types.get(opnds[0])
                        t1 = val_types.get(opnds[1])
                        if VAL_RE.match(opnds[0]) and VAL_RE.match(opnds[1]):
                            if t0 is not None:
                                check_type_matches(opnds[1], t0, val_types, types, errors, lno, op)
                        elif VAL_RE.match(opnds[0]) and t0 is not None:
                            if not (is_int_type(t0, types) or (op in ("eq", "ne") and is_bool_type(t0, types))):
                                errors.append(f"line {lno}: {op} operand type mismatch ({t0})")
                        elif VAL_RE.match(opnds[1]) and t1 is not None:
                            if not (is_int_type(t1, types) or (op in ("eq", "ne") and is_bool_type(t1, types))):
                                errors.append(f"line {lno}: {op} operand type mismatch ({t1})")

                    if op == "and" and len(opnds) == 2:
                        if not (is_bool_type(res_tid, types) or is_int_type(res_tid, types)):
                            errors.append(f"line {lno}: and result must be bool or int")
                        check_type_matches(opnds[0], res_tid, val_types, types, errors, lno, "and")
                        check_type_matches(opnds[1], res_tid, val_types, types, errors, lno, "and")

                    if op == "cast.wrap" and len(opnds) == 1:
                        if not is_int_type(res_tid, types):
                            errors.append(f"line {lno}: cast.wrap target must be int, got {res_tid}")

                    if enforce_dex_policies and op in TRAPPING_DEX_FORBIDDEN:
                        errors.append(f"line {lno}: forbidden trapping DEX op '{op}' (use wrapping variant)")

                    if enforce_dex_policies and op in ("div", "rem") and len(opnds) == 2:
                        a_op, b_op = opnds[0], opnds[1]
                        res_info = parse_type_info(types[int(res_tid[1:], 10)])
                        zero_guarded = False
                        ovf_guarded = False
                        need_ovf = res_info[0] == "int" and res_info[1]
                        min_lit = "-9223372036854775808" if res_info[2] == 64 else "-2147483648"
                        for pblk, (tkind, cond, targs) in term_info.items():
                            if tkind != "cbr" or len(targs) != 2:
                                continue
                            cdef = val_defs.get(cond)
                            if cdef is None:
                                continue
                            _, _, _, cop, copnds = cdef
                            t_tgt, f_tgt = targs[0][0], targs[1][0]
                            false_dom = not reachable_without_edge(edges, "b0", bname, pblk, f_tgt)
                            true_dom = not reachable_without_edge(edges, "b0", bname, pblk, t_tgt)
                            if cop == "eq" and len(copnds) == 2 and copnds[0] == b_op and copnds[1] == "0" and false_dom:
                                zero_guarded = True
                            if cop == "ne" and len(copnds) == 2 and copnds[0] == b_op and copnds[1] == "0" and true_dom:
                                zero_guarded = True
                            if need_ovf and cop == "and" and len(copnds) == 2 and false_dom:
                                d0 = val_defs.get(copnds[0])
                                d1 = val_defs.get(copnds[1])
                                if d0 is not None and d1 is not None:
                                    pair = [(d0[3], d0[4]), (d1[3], d1[4])]
                                    has_min = ("eq", [a_op, min_lit]) in pair
                                    has_neg1 = ("eq", [b_op, "-1"]) in pair
                                    if has_min and has_neg1:
                                        ovf_guarded = True
                        if not zero_guarded or (need_ovf and not ovf_guarded):
                            errors.append(f"line {lno}: unguarded {op} without dominating divisor!=0 and width-matched INT_MIN/-1 cbr guards")

                    if enforce_dex_policies and op == "addr.elem" and len(opnds) == 2:
                        base_ptr, idx_op = opnds[0], opnds[1]
                        src_slice = slice_ptr_src.get(base_ptr)
                        matched_cb = False
                        matched_len_val = None
                        for cb_blk, cb_pos, cb_idx, cb_len in bounds_checks:
                            cb_dom = (cb_blk == bname and cb_pos < ipos) or (
                                cb_blk != bname and cb_blk in dom.get(bname, set())
                            )
                            if cb_dom and cb_idx == idx_op:
                                if src_slice is None or slice_len_src.get(cb_len) == src_slice:
                                    matched_cb = True
                                    matched_len_val = cb_len
                                    break
                        if not matched_cb:
                            errors.append(f"line {lno}: addr.elem in {bname} missing dominating matching check.bounds")
                        if src_slice is not None and matched_len_val is not None:
                            bounds_branch_ok = False
                            for pblk, (tkind, cond, targs) in term_info.items():
                                if tkind != "cbr" or len(targs) != 2:
                                    continue
                                cdef = val_defs.get(cond)
                                if cdef is None:
                                    continue
                                _, _, _, cop, copnds = cdef
                                t_tgt, f_tgt = targs[0][0], targs[1][0]
                                false_dom = not reachable_without_edge(edges, "b0", bname, pblk, f_tgt)
                                true_dom = not reachable_without_edge(edges, "b0", bname, pblk, t_tgt)
                                if cop == "ge" and copnds == [idx_op, matched_len_val] and false_dom:
                                    bounds_branch_ok = True
                                if cop == "lt" and copnds == [idx_op, matched_len_val] and true_dom:
                                    bounds_branch_ok = True
                            if not bounds_branch_ok:
                                errors.append(f"line {lno}: addr.elem in {bname} missing dominating bounds-check cbr polarity")
                            has_null_eq = any(
                                d[3] == "eq" and len(d[4]) == 2 and d[4][1] in ("0", "1")
                                for d in val_defs.values()
                            )
                            if has_null_eq:
                                null_branch_ok = False
                                for pblk, (tkind, cond, targs) in term_info.items():
                                    if tkind != "cbr" or len(targs) != 2:
                                        continue
                                    cdef = val_defs.get(cond)
                                    if cdef is None:
                                        continue
                                    _, _, _, cop, copnds = cdef
                                    t_tgt, f_tgt = targs[0][0], targs[1][0]
                                    false_dom = not reachable_without_edge(edges, "b0", bname, pblk, f_tgt)
                                    true_dom = not reachable_without_edge(edges, "b0", bname, pblk, t_tgt)
                                    if cop == "eq" and len(copnds) == 2 and copnds[1] == "0" and is_int_type(val_types.get(copnds[0]), types) and false_dom:
                                        null_branch_ok = True
                                    if cop == "ne" and len(copnds) == 2 and copnds[1] == "0" and is_int_type(val_types.get(copnds[0]), types) and true_dom:
                                        null_branch_ok = True
                                if not null_branch_ok:
                                    errors.append(f"line {lno}: addr.elem in {bname} missing dominating null-handle==0 cbr guard")
                else:
                    if bname == "b0":
                        seen_non_slot_b0 = True
                    op = work[0]
                    if len(work) < 2 or work[1] != "()":
                        errors.append(f"line {lno}: effect op must print '()' result type, got '{' '.join(work)}'")
                        continue
                    opnds = work[2:]
                    if op in EFF_OP0:
                        if len(opnds) != 0:
                            errors.append(f"line {lno}: {op} expects 0 operands")
                    elif op in EFF_OP2:
                        if len(opnds) != 2 or not all(is_valid_opnd(x) for x in opnds):
                            errors.append(f"line {lno}: {op} expects 2 operands")
                        elif op == "store":
                            pt = val_types.get(opnds[0])
                            pp = ptr_parts(pt, types)
                            if pp is None or pp[4]:
                                errors.append(f"line {lno}: store expects thin pointer")
                            elif not pp[1]:
                                errors.append(f"line {lno}: store through a shared pointer")
                            else:
                                check_type_matches(opnds[1], pp[2], val_types, types, errors, lno, "store value")
                        elif op == "check.bounds":
                            for x in opnds:
                                if VAL_RE.match(x) and not is_unsigned_int_type(val_types.get(x), types):
                                    errors.append(f"line {lno}: check.bounds operand {x} must be unsigned int")
                    elif op == "call":
                        if len(opnds) < 1 or not FNREF_RE.match(opnds[0]):
                            errors.append(f"line {lno}: effect call expects fn ref callee")
                        elif opnds[0] not in fn_headers:
                            errors.append(f"line {lno}: unknown callee {opnds[0]}")
                        else:
                            cname, cparams, cret, _, _ = fn_headers[opnds[0]]
                            cargs = opnds[1:]
                            if cret is not None:
                                errors.append(f"line {lno}: non-void fn {opnds[0]} called as effect")
                            if len(cargs) != len(cparams):
                                errors.append(f"line {lno}: call arity mismatch ({len(cargs)} vs {len(cparams)})")
                            else:
                                for ca, cp in zip(cargs, cparams):
                                    check_type_matches(ca, cp, val_types, types, errors, lno, "effect call arg")
                            if len(cparams) == 0 and cret is None and "safepoint" in cname:
                                safepoint_blocks.add(bname)
                        check_val_dom(opnds[1:], bname, ipos, lno)
                    else:
                        errors.append(f"line {lno}: unknown effect opcode '{op}'")
                    if op != "call":
                        check_val_dom(opnds, bname, ipos, lno)

            if b["term"] is not None:
                tlno, ttoks = b["term"]
                tpos = len(b["insts"])
                top = ttoks[0]
                if top == "br":
                    targs = parse_target_list(ttoks[1:], [], tlno)
                    for tgt, args in targs:
                        check_val_dom(args, bname, tpos, tlno)
                        if tgt not in blk_map:
                            errors.append(f"line {tlno}: br target {tgt} does not exist")
                        else:
                            if tgt == "b0":
                                errors.append(f"line {tlno}: branch to entry block b0 is forbidden")
                            tparams = blk_map[tgt]["params"]
                            if len(args) != len(tparams):
                                errors.append(f"line {tlno}: br target {tgt} arity mismatch ({len(args)} vs {len(tparams)})")
                            else:
                                for a, (_, pt) in zip(args, tparams):
                                    check_type_matches(a, pt, val_types, types, errors, tlno, f"br {tgt}")
                elif top == "cbr":
                    if len(ttoks) >= 2 and is_valid_opnd(ttoks[1]):
                        check_val_dom([ttoks[1]], bname, tpos, tlno)
                        if not VAL_RE.match(ttoks[1]) or not is_bool_type(val_types.get(ttoks[1]), types):
                            errors.append(f"line {tlno}: cbr condition {ttoks[1]} must be bool")
                    targs = parse_target_list(ttoks[2:], [], tlno)
                    for tgt, args in targs:
                        check_val_dom(args, bname, tpos, tlno)
                        if tgt not in blk_map:
                            errors.append(f"line {tlno}: cbr target {tgt} does not exist")
                        else:
                            if tgt == "b0":
                                errors.append(f"line {tlno}: branch to entry block b0 is forbidden")
                            tparams = blk_map[tgt]["params"]
                            if len(args) != len(tparams):
                                errors.append(f"line {tlno}: cbr target {tgt} arity mismatch ({len(args)} vs {len(tparams)})")
                            else:
                                for a, (_, pt) in zip(args, tparams):
                                    check_type_matches(a, pt, val_types, types, errors, tlno, f"cbr {tgt}")
                elif top == "switch":
                    if len(ttoks) >= 2 and is_valid_opnd(ttoks[1]):
                        check_val_dom([ttoks[1]], bname, tpos, tlno)
                        if VAL_RE.match(ttoks[1]) and not is_int_type(val_types.get(ttoks[1]), types):
                            errors.append(f"line {tlno}: switch scrutinee must be int")
                    cases, default_tgt = parse_switch_targets(ttoks[2:], [], tlno)
                    all_sw = [(blk, args) for _, blk, args in cases]
                    if default_tgt is not None:
                        all_sw.append(default_tgt)
                    for tgt, args in all_sw:
                        check_val_dom(args, bname, tpos, tlno)
                        if tgt not in blk_map:
                            errors.append(f"line {tlno}: switch target {tgt} does not exist")
                        else:
                            if tgt == "b0":
                                errors.append(f"line {tlno}: branch to entry block b0 is forbidden")
                            tparams = blk_map[tgt]["params"]
                            if len(args) != len(tparams):
                                errors.append(f"line {tlno}: switch target {tgt} arity mismatch ({len(args)} vs {len(tparams)})")
                            else:
                                for a, (_, pt) in zip(args, tparams):
                                    check_type_matches(a, pt, val_types, types, errors, tlno, f"switch {tgt}")
                elif top == "ret":
                    if ret_tid is None and len(ttoks) != 1:
                        errors.append(f"line {tlno}: void fn ret must have no operand")
                    elif ret_tid is not None and len(ttoks) != 2:
                        errors.append(f"line {tlno}: non-void fn ret must have 1 operand")
                    elif len(ttoks) == 2:
                        if not is_valid_opnd(ttoks[1]):
                            errors.append(f"line {tlno}: invalid ret operand '{ttoks[1]}'")
                        check_val_dom([ttoks[1]], bname, tpos, tlno)
                        check_type_matches(ttoks[1], ret_tid, val_types, types, errors, tlno, "ret")
                elif top == "unreachable":
                    if len(ttoks) != 1:
                        errors.append(f"line {tlno}: unreachable takes no operands")

        reachable = set()
        stack = ["b0"]
        while stack:
            cur = stack.pop()
            if cur in reachable or cur not in edges:
                continue
            reachable.add(cur)
            for nxt in edges[cur]:
                if nxt not in reachable:
                    stack.append(nxt)
        for b in blocks:
            if b["name"] not in reachable:
                errors.append(f"line {b['lineno']}: unreachable block {b['name']} from b0")

        if enforce_dex_policies:
            for src in back_edge_sources:
                if src not in safepoint_blocks:
                    errors.append(f"fn {fn_id} block {src}: loop back-edge missing safepoint poll")

    return errors


GOLDEN_MODULE = "\n".join([
    'stave.ir 4 "aarch64-linux" release lowered',
    "type t0 int u 32",
    "type t1 int u 64",
    "type t2 int u size",
    "type t3 int s 32",
    "type t4 bool",
    "type t5 slice t3",
    "type t6 ref t5",
    "type t7 ref mut t0",
    "type t8 ptr const t3",
    "type t9 fntype t3 t3 -> t3",
    'site 0 "dex_aot.stv" 1 1 dex.cha_target',
    'site 1 "dex_aot.stv" 10 3 dex.arith_div_rem',
    'site 2 "dex_aot.stv" 20 3 dex.array_get',
    'site 3 "dex_aot.stv" 30 3 dex.dispatch_loop',
    "fn @0 dex.cha_target(t3, t3) -> t3 site 0 {",
    "b0(%0: t3, %1: t3):",
    "  %2 = add.wrap t3 %0 %1",
    "  %3 = sub.wrap t3 %2 %1",
    "  %4 = mul.wrap t3 %3 %0",
    "  %5 = and t3 %1 31",
    "  %6 = shl.wrap t3 %4 %5",
    "  %7 = shr.wrap t3 %6 %5",
    "  %8 = cast.wrap t0 %7",
    "  %9 = cast.wrap t0 %1",
    "  %10 = and t0 %9 31",
    "  %11 = shr.wrap t0 %8 %10",
    "  %12 = cast.wrap t3 %11",
    "  ret %12",
    "}",
    "fn @1 dex.safepoint_poll() site 0 {",
    "b0():",
    "  ret",
    "}",
    "fn @2 dex.arith_div_rem(t3, t3) -> t3 site 1 {",
    "b0(%0: t3, %1: t3):",
    "  %2 = slot t7",
    "  %3 = eq t4 %1 0",
    "  cbr %3 b1() b2()",
    "b1():",
    "  store () %2 3 !1",
    "  br b5(0, 3)",
    "b2():",
    "  %4 = eq t4 %0 -2147483648",
    "  %5 = eq t4 %1 -1",
    "  %6 = and t4 %4 %5",
    "  cbr %6 b3() b4()",
    "b3():",
    "  br b5(-2147483648, 0)",
    "b4():",
    "  %7 = div t3 %0 %1 !1",
    "  br b5(%7, 0)",
    "b5(%8: t3, %9: t0):",
    "  store () %2 %9 !1",
    "  ret %8",
    "}",
    "fn @3 dex.array_get(t6, t1, t2) -> t3 site 2 {",
    "b0(%0: t6, %1: t1, %2: t2):",
    "  %3 = slot t7",
    "  %4 = eq t4 %1 0",
    "  cbr %4 b1() b2()",
    "b1():",
    "  store () %3 1 !2",
    "  br b5(0, 1)",
    "b2():",
    "  %5 = slice.len t2 %0",
    "  %6 = ge t4 %2 %5",
    "  cbr %6 b3() b4()",
    "b3():",
    "  store () %3 2 !2",
    "  br b5(0, 2)",
    "b4():",
    "  check.bounds () %2 %5 !2",
    "  %7 = slice.ptr t8 %0",
    "  %8 = addr.elem t8 %7 %2 !2",
    "  %9 = load t3 %8 !2",
    "  br b5(%9, 0)",
    "b5(%10: t3, %11: t0):",
    "  store () %3 %11 !2",
    "  ret %10",
    "}",
    "fn @4 dex.dispatch_loop(t3, t3, t9) -> t3 site 3 {",
    "b0(%0: t3, %1: t3, %2: t9):",
    "  %3 = call t3 @0 %0 %1 !3",
    "  %4 = call.ind t3 %2 %3 %1 !3",
    "  br b1(%4, 0)",
    "b1(%5: t3, %6: t3):",
    "  %7 = lt t4 %6 %1",
    "  cbr %7 b2() b3()",
    "b2():",
    "  call () @1 !3",
    "  %8 = add.wrap t3 %5 %6",
    "  %9 = add.wrap t3 %6 1",
    "  br b1(%8, %9)",
    "b3():",
    "  ret %5",
    "}",
]) + "\n"

GOLDEN_WIDE_REM_MODULE = "\n".join([
    'stave.ir 4 "aarch64-linux" release lowered',
    "type t0 int u 32",
    "type t1 int s 64",
    "type t2 bool",
    "type t3 ref mut t0",
    'site 0 "dex_aot.stv" 50 1 dex.wide_rem',
    "fn @0 dex.wide_rem(t1, t1) -> t1 site 0 {",
    "b0(%0: t1, %1: t1):",
    "  %2 = slot t3",
    "  %3 = eq t2 %1 0",
    "  cbr %3 b1() b2()",
    "b1():",
    "  store () %2 3 !0",
    "  br b5(0, 3)",
    "b2():",
    "  %4 = eq t2 %0 -9223372036854775808",
    "  %5 = eq t2 %1 -1",
    "  %6 = and t2 %4 %5",
    "  cbr %6 b3() b4()",
    "b3():",
    "  br b5(0, 0)",
    "b4():",
    "  %7 = rem t1 %0 %1 !0",
    "  br b5(%7, 0)",
    "b5(%8: t1, %9: t0):",
    "  store () %2 %9 !0",
    "  ret %8",
    "}",
]) + "\n"


def verify_dex2ir_source_parity():
    repo_root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    dex2ir_path = os.path.join(repo_root, "dex", "dex2ir", "src", "lib.stv")
    with open(dex2ir_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    required_snippets = [
        'stave.ir 4 \\"aarch64-linux\\" release lowered\\n',
        "type t0 int u 32\\n",
        "type t1 int u 64\\n",
        "type t2 int u size\\n",
        "type t3 int s 32\\n",
        "type t4 bool\\n",
        "type t5 slice t3\\n",
        "type t6 ref t5\\n",
        "type t7 ref mut t0\\n",
        "type t8 ptr const t3\\n",
        "type t9 fntype t3 t3 -> t3\\n",
        'site 0 \\"dex_aot.stv\\" 1 1 dex.cha_target\\n',
        'site 1 \\"dex_aot.stv\\" 10 3 dex.arith_div_rem\\n',
        'site 2 \\"dex_aot.stv\\" 20 3 dex.array_get\\n',
        'site 3 \\"dex_aot.stv\\" 30 3 dex.dispatch_loop\\n',
        "pub fn finalize_ir(",
        "pub fn emit_dex_ushr_wrap(",
        "buf.len = 0usize;",
        "IrError.MissingReturn",
        "blocks_valid_nonzero_distinct",
    ]
    missing = [s for s in required_snippets if s not in src]
    return missing


def build_positive_checks():
    valid_checked = "\n".join([
        'stave.ir 4 "aarch64-linux" release checked',
        "decl d0 struct app.Box",
        "type t0 int s 32",
        "type t1 bool",
        "type t2 adt d0",
        "type t3 slice t0",
        "type t4 ref t3",
        "type t5 int u size",
        "type t6 ptr const t0",
        "shape t2 struct t0",
        'site 0 "app.stv" 1 1 app.main',
        "static 0 t0 app.VAL",
        "data 0 0 x01000000",
        "main @1",
        "cell d0",
        'fn @0 ext_fn(t0) -> t0 symbol "ext_fn" known unbuilt',
        "fn @1 app.main(t4, t5, t0) -> t0 site 0 {",
        "b0(%0: t4, %1: t5, %2: t0):",
        "  %3 = slice.len t5 %0",
        "  %4 = ge t1 %1 %3",
        "  cbr %4 b1() b2()",
        "b1():",
        "  ret 0",
        "b2():",
        "  check.bounds () %1 %3 !0",
        "  switch %2 0:b3() _:b4()",
        "b3():",
        "  %5 = slice.ptr t6 %0",
        "  %6 = addr.elem t6 %5 %1 !0",
        "  %7 = load t0 %6 !0",
        "  ret %7",
        "b4():",
        "  ret %2",
        "}",
        "claim @1 pre checked zero <= p 2 0",
    ]) + "\n"
    return [("valid_checked_v04_features", valid_checked)]


def build_negative_mutations():
    return [
        ("naive_trapping_add", GOLDEN_MODULE.replace("add.wrap t3 %0 %1", "add t3 %0 %1")),
        ("naive_trapping_sub", GOLDEN_MODULE.replace("sub.wrap t3 %2 %1", "sub t3 %2 %1")),
        ("naive_trapping_mul", GOLDEN_MODULE.replace("mul.wrap t3 %3 %0", "mul t3 %3 %0")),
        ("naive_trapping_neg", GOLDEN_MODULE.replace("  %2 = add.wrap t3 %0 %1", "  %2 = neg t3 %0")),
        ("unguarded_div", GOLDEN_MODULE.replace("  %4 = eq t4 %0 -2147483648\n  %5 = eq t4 %1 -1\n  %6 = and t4 %4 %5", "  %4 = eq t4 %0 1\n  %5 = eq t4 %1 2\n  %6 = and t4 %4 %5")),
        ("div_guard_checks_dividend", GOLDEN_MODULE.replace("%3 = eq t4 %1 0", "%3 = eq t4 %0 0")),
        ("div_guard_swapped_ovf", GOLDEN_MODULE.replace("  %4 = eq t4 %0 -2147483648\n  %5 = eq t4 %1 -1", "  %4 = eq t4 %1 -2147483648\n  %5 = eq t4 %0 -1")),
        ("div_guard_unused_and", GOLDEN_MODULE.replace("  cbr %6 b3() b4()", "  cbr %3 b3() b4()")),
        ("div_guard_inverted_ovf_cbr", GOLDEN_MODULE.replace("  cbr %6 b3() b4()", "  cbr %6 b4() b3()")),
        ("div_guard_inverted_zero_cbr", GOLDEN_MODULE.replace("  cbr %3 b1() b2()", "  cbr %3 b2() b1()")),
        ("div_guard_swapped_div_operands", GOLDEN_MODULE.replace("%7 = div t3 %0 %1 !1", "%7 = div t3 %1 %0 !1")),
        ("wide_rem_32bit_min_guard", GOLDEN_WIDE_REM_MODULE.replace("-9223372036854775808", "-2147483648")),
        ("unsized_slice_param", GOLDEN_MODULE.replace("fn @3 dex.array_get(t6, t1, t2)", "fn @3 dex.array_get(t5, t1, t2)").replace("b0(%0: t6, %1: t1, %2: t2):", "b0(%0: t5, %1: t1, %2: t2):")),
        ("unused_type_in_module", GOLDEN_MODULE.replace("type t9 fntype t3 t3 -> t3\n", "type t9 fntype t3 t3 -> t3\ntype t10 int u 8\n")),
        ("duplicate_type_key", GOLDEN_MODULE.replace("type t9 fntype t3 t3 -> t3\n", "type t9 fntype t3 t3 -> t3\ntype t10 int s 32\n")),
        ("type_cycle", GOLDEN_MODULE.replace("type t5 slice t3", "type t5 ref t6")),
        ("unclosed_fn_body_eof", GOLDEN_MODULE[:-2]),
        ("non_dense_type_ids", GOLDEN_MODULE.replace("type t1 int u 64", "type t20 int u 64")),
        ("out_of_order_section", GOLDEN_MODULE.replace('type t9 fntype t3 t3 -> t3\nsite 0 "dex_aot.stv" 1 1 dex.cha_target', 'site 0 "dex_aot.stv" 1 1 dex.cha_target\ntype t9 fntype t3 t3 -> t3')),
        ("slot_after_non_slot_in_b0", GOLDEN_MODULE.replace("  %2 = slot t7\n  %3 = eq t4 %1 0", "  %3 = eq t4 %1 0\n  %2 = slot t7")),
        ("b0_param_mismatch", GOLDEN_MODULE.replace("fn @0 dex.cha_target(t3, t3) -> t3 site 0 {\nb0(%0: t3, %1: t3):", "fn @0 dex.cha_target(t3, t3) -> t3 site 0 {\nb0(%0: t3, %1: t0):")),
        ("br_target_arity_mismatch", GOLDEN_MODULE.replace("br b5(0, 3)", "br b5(0)")),
        ("br_target_type_mismatch", GOLDEN_MODULE.replace("br b5(%7, 0)", "br b5(%2, 0)")),
        ("missing_block_terminator", GOLDEN_MODULE.replace("  ret %12\n}", "}")),
        ("unreachable_block", GOLDEN_MODULE.replace("  ret %5\n}", "  ret %5\nb4():\n  unreachable\n}")),
        ("comment_in_canonical_output", f"{HASH_CH} illegal comment\n" + GOLDEN_MODULE),
        ("blank_line_in_canonical_output", GOLDEN_MODULE.replace("type t1 int u 64", "\ntype t1 int u 64")),
        ("bad_header_version_3", GOLDEN_MODULE.replace("stave.ir 4 ", "stave.ir 3 ")),
        ("empty_target_header", GOLDEN_MODULE.replace('"aarch64-linux"', '""')),
        ("unknown_opcode", GOLDEN_MODULE.replace("add.wrap t3 %0 %1", "bogus.op t3 %0 %1")),
        ("missing_check_bounds", GOLDEN_MODULE.replace("  check.bounds () %2 %5 !2\n", "")),
        ("wrong_check_bounds_operands", GOLDEN_MODULE.replace("  check.bounds () %2 %5 !2\n", "  check.bounds () 0 1 !2\n")),
        ("inverted_bounds_lt_check", GOLDEN_MODULE.replace("%6 = ge t4 %2 %5", "%6 = lt t4 %2 %5")),
        ("wrong_null_check_eq_1", GOLDEN_MODULE.replace("%4 = eq t4 %1 0", "%4 = eq t4 %1 1")),
        ("missing_safepoint_on_back_edge", GOLDEN_MODULE.replace("  call () @1 !3\n", "")),
        ("non_safepoint_callee_on_back_edge", GOLDEN_MODULE.replace("  call () @1 !3\n", "  call () @0 !3\n")),
        ("call_wrong_arity", GOLDEN_MODULE.replace("call () @1 !3", "call () @1 %0 !3")),
        ("branch_to_b0", GOLDEN_MODULE.replace("  br b1(%8, %9)", "  br b0(%8, %9, %2)")),
        ("use_before_def_same_block", GOLDEN_MODULE.replace("  %2 = add.wrap t3 %0 %1\n  %3 = sub.wrap t3 %2 %1", "  %2 = add.wrap t3 %3 %1\n  %3 = sub.wrap t3 %0 %1")),
        ("non_dominating_sibling_use", GOLDEN_MODULE.replace("  store () %2 3 !1", "  store () %2 %7 !1")),
        ("non_bool_cbr_cond", GOLDEN_MODULE.replace("  cbr %3 b1() b2()", "  cbr %0 b1() b2()")),
        ("shr_on_bool", GOLDEN_MODULE.replace("  %7 = shr.wrap t3 %6 %5", "  %7 = shr.wrap t4 %6 %5")),
        ("store_into_shared_ptr", GOLDEN_MODULE.replace("  %9 = load t3 %8 !2", "  store () %8 3 !2\n  %9 = load t3 %8 !2")),
        ("fntype_trailing_garbage", GOLDEN_MODULE.replace("type t9 fntype t3 t3 -> t3", "type t9 fntype t3 t3 -> t3 bogus_feat")),
        ("invalid_fn_path", GOLDEN_MODULE.replace("dex.cha_target", "dex.cha_target<t3>")),
        ("redundant_hex_escape", GOLDEN_MODULE.replace('"dex_aot.stv"', '"dex_\\x41ot.stv"')),
        ("negative_array_len", GOLDEN_MODULE.replace("type t9 fntype t3 t3 -> t3\n", "type t9 fntype t3 t3 -> t3\ntype t10 array t3 -5\n")),
        ("non_dense_fn_ids", GOLDEN_MODULE.replace("fn @4 dex.dispatch_loop", "fn @1 dex.dispatch_loop")),
        ("non_dense_block_ids", GOLDEN_MODULE.replace("b5(%8: t3, %9: t0):", "b42(%8: t3, %9: t0):").replace("br b5(", "br b42(")),
        ("non_dense_value_ids", GOLDEN_MODULE.replace("%7 = shr.wrap t3 %6 %5", "%77 = shr.wrap t3 %6 %5").replace("%8 = cast.wrap t0 %7", "%8 = cast.wrap t0 %77")),
        ("cbr_same_target_div_bypass", "\n".join([
            'stave.ir 4 "aarch64-linux" release lowered',
            "type t0 int s 32",
            "type t1 bool",
            'site 0 "dex_aot.stv" 1 1 dex.div',
            "fn @0 dex.div(t0, t0) -> t0 site 0 {",
            "b0(%0: t0, %1: t0):",
            "  %2 = eq t1 %1 0",
            "  cbr %2 b1() b1()",
            "b1():",
            "  %3 = eq t1 %0 -2147483648",
            "  %4 = eq t1 %1 -1",
            "  %5 = and t1 %3 %4",
            "  cbr %5 b2() b2()",
            "b2():",
            "  %6 = div t0 %0 %1 !0",
            "  ret %6",
            "}",
        ]) + "\n"),
        ("switch_target_arity_mismatch", "\n".join([
            'stave.ir 4 "aarch64-linux" release lowered',
            "type t0 int s 32",
            'site 0 "dex_aot.stv" 1 1 dex.sw',
            "fn @0 dex.sw(t0) -> t0 site 0 {",
            "b0(%0: t0):",
            "  switch %0 0:b1() _:b1(999, 888)",
            "b1(%1: t0):",
            "  ret %1",
            "}",
        ]) + "\n"),
        ("cmp_mismatched_operand_types", GOLDEN_MODULE.replace("%3 = eq t4 %1 0", "%3 = eq t4 %0 %2")),
    ]


def main():
    g1_errs = validate_module(GOLDEN_MODULE, enforce_dex_policies=True)
    if g1_errs:
        print("FAIL golden module:", g1_errs)
        return 1
    g2_errs = validate_module(GOLDEN_WIDE_REM_MODULE, enforce_dex_policies=True)
    if g2_errs:
        print("FAIL golden wide rem module:", g2_errs)
        return 1

    missing_parity = verify_dex2ir_source_parity()
    if missing_parity:
        print("FAIL dex2ir source parity missing:", missing_parity)
        return 1

    for pname, pmod in build_positive_checks():
        perrs = validate_module(pmod, enforce_dex_policies=False, enforce_canonical_types=False)
        if perrs:
            print(f"FAIL positive check {pname}:", perrs)
            return 1

    mutations = build_negative_mutations()
    caught = 0
    for name, mutated in mutations:
        errs = validate_module(mutated, enforce_dex_policies=True)
        if not errs:
            print(f"FAIL mutation not caught: {name}")
            return 1
        caught += 1

    print(
        f"verify_dex2ir_ebnf: 2/2 golden modules PASS, 1/1 v0.4 positive PASS, dex2ir parity PASS, {caught}/{len(mutations)} adversarial mutations CAUGHT"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
