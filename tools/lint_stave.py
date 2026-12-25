import os
import re
import sys

RUST_ATTR = chr(35) + "["
HASH_CHAR = chr(35)
BLOCK_OPEN = "/" + "*"
BLOCK_CLOSE = "*" + "/"
LINE_COMMENT = "/" + "/"
PATH_SEP = ":" + ":"

FORBIDDEN_SUBSTRINGS = [
    ("rust-attr", RUST_ATTR),
    ("rust-println", "println!"),
    ("rust-vec-macro", "vec!"),
    ("rust-format-macro", "format!"),
    ("rust-assert-macro", "assert!"),
    ("rust-never-arrow", "-> !"),
    ("rust-if-let", "if let "),
    ("rust-while-let", "while let "),
    ("rust-crate-path", "crate" + PATH_SEP),
    ("rust-pub-use", "pub use "),
]

FORBIDDEN_REGEXES = [
    ("rust-use", re.compile(r"(?m)^\s*use\s+")),
    ("rust-mod", re.compile(r"(?m)^\s*(?:pub\s+)?mod\s+[A-Za-z_][A-Za-z0-9_]*\s*[;{]")),
    ("rust-lifetime", re.compile(r"'[a-z][A-Za-z0-9_]*\b(?!')")),
    ("rust-derive", re.compile(r"\bderive\s*\(")),
    ("rust-where-clause", re.compile(r"\bwhere\s+[A-Za-z_][A-Za-z0-9_]*\s*:")),
    ("rust-path-sep", re.compile(r"[A-Za-z0-9_]::[A-Za-z_]")),
]

UNQUALIFIED_VARIANT_RE = re.compile(
    r"(?<![A-Za-z0-9_.])(Some|Ok|Err)\s*\(|(?<![A-Za-z0-9_.])(None)(?![A-Za-z0-9_])"
)

UNSAFE_KW_RE = re.compile(r"\bunsafe\b")
VALUE_UNSAFE_BLOCK_RE = re.compile(r"(?:=|\breturn\b|,|\()\s*unsafe\s*\(\s*\"(?:\\.|[^\"\\])*\"\s*\)\s*\{")
MULTILINE_UNSAFE_RE = re.compile(r"\s*\(\s*\"(?:\\.|[^\"\\])*\"\s*\)")

STRUCT_LIT_RE = re.compile(r"(?<![A-Za-z0-9_.])([A-Z][A-Za-z0-9_]*)\s*\{")
SHORTHAND_FIELD_RE = re.compile(r"\b[A-Z][A-Za-z0-9_]*(?:::<[^>]+>)?\.\{([^}]*)\}")
EXTERN_INTRINSIC_RE = re.compile(r'extern\s+"stave-intrinsic"')
EXTERN_C_NEVER_RE = re.compile(r'extern\s+"C"\s+fn\s+[A-Za-z_][A-Za-z0-9_]*\s*\([^)]*\)\s*->\s*never\b')
MUST_CONSUME_RE = re.compile(r"\bimpl\b[^{]*\bMustConsume\b")
UNTYPED_LET_INT_RE = re.compile(r"^\s*let\s+(?:mut\s+)?[A-Za-z_][A-Za-z0-9_]*\s*=\s*-?[0-9]+\s*;")
VALUE_IF_BRACE_RE = re.compile(r"(?:=|\breturn\b)\s*if\b[^{;]*\{")
OVERFLOW_CHECK_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\+\s*([A-Za-z0-9_]+)\s*>\s*[^|&;]*\|\|\s*\1\s*\+\s*\2\s*<\s*\1")
VALUE_MATCH_RE = re.compile(r"(?:=|\breturn\b|,|\()\s*match\b[^{;]*\{")
MATCH_CONST_ARM_RE = re.compile(r"(?:^|[\s{,])(?:[a-z_][a-z0-9_]*\.)?([A-Z][A-Z0-9_]{2,})\s*=>")
BANG_INT_RE = re.compile(r"!\s*[0-9]+")
FN_RET_REF_RE = re.compile(r"\bfn\s+[A-Za-z_][A-Za-z0-9_]*\s*(?:<[^>]*>)?\s*\([^)]*\)\s*->\s*&")

UNKNOWN_TOML_KEYS = {"fp", "bti", "pac_ret", "hal"}
CONTROL_TYPE_ALLOW = {"Self"}


def strip_strings_and_check_newlines(path, text, errors):
    out = []
    i = 0
    n = len(text)
    lineno = 1
    while i < n:
        ch = text[i]
        if ch == "\n":
            lineno += 1
            out.append("\n")
            i += 1
            continue
        if ch == '"':
            start_line = lineno
            out.append('"')
            i += 1
            closed = False
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    nxt = text[i + 1]
                    if nxt == "\n":
                        lineno += 1
                        out.append("\n")
                    else:
                        out.append("  ")
                    i += 2
                    continue
                if c == "\n":
                    errors.append(f"{path}:{start_line}: raw newline inside string literal (E0015)")
                    lineno += 1
                    out.append("\n")
                    i += 1
                    continue
                if c == '"':
                    out.append('"')
                    i += 1
                    closed = True
                    break
                out.append(" ")
                i += 1
            if not closed:
                errors.append(f"{path}:{start_line}: unterminated string literal")
            continue
        if ch == "'" and i + 2 < n:
            if text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if text[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def check_comments_code(path, code, errors):
    for lineno, line in enumerate(code.splitlines(), 1):
        if LINE_COMMENT in line:
            errors.append(f"{path}:{lineno}: forbidden line comment marker")
        if BLOCK_OPEN in line or BLOCK_CLOSE in line:
            errors.append(f"{path}:{lineno}: forbidden block comment marker")


def check_balanced(path, code, errors):
    pairs = {")": "(", "]": "[", "}": "{"}
    stack = []
    lineno = 1
    for ch in code:
        if ch == "\n":
            lineno += 1
        elif ch in "([{":
            stack.append((ch, lineno))
        elif ch in ")]}":
            if not stack or stack[-1][0] != pairs[ch]:
                errors.append(f"{path}:{lineno}: unbalanced delimiter '{ch}'")
                return
            stack.pop()
    if stack:
        ch, open_line = stack[-1]
        errors.append(f"{path}:{open_line}: unclosed delimiter '{ch}'")


def check_substrings_and_regexes(path, code, errors):
    for lineno, line in enumerate(code.splitlines(), 1):
        for tag, token in FORBIDDEN_SUBSTRINGS:
            if token in line:
                errors.append(f"{path}:{lineno}: forbidden {tag} ('{token}')")
        for tag, pat in FORBIDDEN_REGEXES:
            if pat.search(line):
                errors.append(f"{path}:{lineno}: forbidden {tag}")
        if UNTYPED_LET_INT_RE.search(line):
            errors.append(f"{path}:{lineno}: untyped integer literal in let binding (E0202)")
        if VALUE_IF_BRACE_RE.search(line):
            errors.append(f"{path}:{lineno}: value-position if must use 'if c then a else b'")
        if OVERFLOW_CHECK_RE.search(line):
            errors.append(f"{path}:{lineno}: C-style wrapping overflow check traps on '+' in Stave")
        if BANG_INT_RE.search(line):
            errors.append(f"{path}:{lineno}: bitwise NOT on integer must use '~', not '!'")
        if FN_RET_REF_RE.search(line) and "from " not in line:
            errors.append(f"{path}:{lineno}: function returning reference should declare 'from' clause (E0510)")


def check_qualified_variants(path, code, errors):
    for lineno, line in enumerate(code.splitlines(), 1):
        scan_line = line
        if re.match(r"^\s*(?:pub\s+)?fn\s+", line):
            brace = line.find("{")
            if brace == -1:
                continue
            scan_line = line[brace + 1:]
        for match in UNQUALIFIED_VARIANT_RE.finditer(scan_line):
            name = match.group(1) or match.group(2)
            errors.append(
                f"{path}:{lineno}: unqualified variant '{name}' (use Option.{name} or Result.{name})"
            )


def check_struct_literals(path, code, errors):
    for lineno, line in enumerate(code.splitlines(), 1):
        s = line.strip()
        if re.match(r"^(?:\}\s*)?(?:pub\s+)?(?:view\s+)?(?:struct|enum|trait|impl|unsafe|match|for|if|else|while|fn|extern|dispatch)\b", s):
            pass
        else:
            for match in STRUCT_LIT_RE.finditer(line):
                ident = match.group(1)
                if ident in CONTROL_TYPE_ALLOW:
                    continue
                prefix = line[:match.start()]
                stripped_prefix = prefix.rstrip()
                if stripped_prefix.endswith((":", "->", "==", "!=", "<=", ">=", "<", ">", "&", "|", "^")):
                    continue
                if re.search(r"\b(struct|enum|trait|impl|for|view)\s*$", prefix):
                    continue
                errors.append(
                    f"{path}:{lineno}: missing '.{{' in struct literal for '{ident}'"
                )
        is_let_destruct = re.match(r"^let\s+[A-Z][A-Za-z0-9_]*\.\{", s) is not None
        if not is_let_destruct and "=>" not in s:
            for match in SHORTHAND_FIELD_RE.finditer(line):
                body = match.group(1).strip()
                if not body:
                    continue
                for part in body.split(","):
                    item = part.strip()
                    if item and ":" not in item and re.match(r"^[a-z_][a-z0-9_]*$", item):
                        errors.append(
                            f"{path}:{lineno}: field-init shorthand '{item}' is invalid in struct literal (use '{item}: {item}')"
                        )


def check_unsafe_obligations(path, text, code, errors):
    for m in VALUE_UNSAFE_BLOCK_RE.finditer(text):
        lineno = text.count("\n", 0, m.start()) + 1
        errors.append(f"{path}:{lineno}: value-position unsafe must not use braces (E0021)")

    for match in UNSAFE_KW_RE.finditer(code):
        idx = match.start()
        end = match.end()
        lineno = code.count("\n", 0, idx) + 1
        line_start = code.rfind("\n", 0, idx) + 1
        before = code[line_start:idx]
        if re.search(r"\bwithout\([^)]*$", before):
            continue
        after_raw = text[end:min(len(text), end + 512)]
        if MULTILINE_UNSAFE_RE.match(after_raw):
            continue
        if after_raw.lstrip().startswith('"'):
            errors.append(f"{path}:{lineno}: unsafe must use unsafe(\"reason\") syntax")
            continue
        errors.append(f"{path}:{lineno}: unsafe missing mandatory obligation string")


def check_stave_v07_semantics(path, text, code, errors, pkg_kind):
    for m in EXTERN_INTRINSIC_RE.finditer(text):
        lineno = text.count("\n", 0, m.start()) + 1
        errors.append(f"{path}:{lineno}: extern \"stave-intrinsic\" forbidden outside shipped std/runtime (E0805)")
    for m in MUST_CONSUME_RE.finditer(code):
        lineno = code.count("\n", 0, m.start()) + 1
        errors.append(f"{path}:{lineno}: unknown trait MustConsume (closed compiler list)")
    if pkg_kind == "lib":
        for m in EXTERN_C_NEVER_RE.finditer(text):
            lineno = text.count("\n", 0, m.start()) + 1
            errors.append(f"{path}:{lineno}: extern \"C\" export in lib package cannot return never (E0815)")

    lines = code.splitlines()
    in_match_depth = 0
    brace_depth = 0
    match_depths = []
    expr_match_depths = []
    fn_without_unsafe = False
    fn_depth = None
    fn_ret_nonunit = False
    uninit_vars = {}

    for lineno, line in enumerate(lines, 1):
        s = line.strip()
        if re.match(r"^(?:pub\s+)?fn\s+[A-Za-z_]", s):
            fn_depth = brace_depth
            fn_without_unsafe = False
            ret_m = re.search(r"->\s*([A-Za-z_(\[]+)", s)
            fn_ret_nonunit = bool(ret_m and ret_m.group(1) not in ("()", "never"))
            uninit_vars = {}
        if fn_depth is not None and brace_depth == fn_depth and "without(" in s:
            wm = re.search(r"without\(([^)]*)\)", s)
            if wm and "unsafe" in wm.group(1):
                fn_without_unsafe = True
        if fn_without_unsafe and (brace_depth > fn_depth or "{" in s):
            scan_u = s[s.find("{") + 1:] if brace_depth == fn_depth and "{" in s else s
            if re.search(r"\bunsafe\s*\(", scan_u):
                errors.append(f"{path}:{lineno}: unsafe block inside function declaring without(unsafe) (E1401)")

        um = re.match(r"^\s*let\s+mut\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*[^=]+;\s*$", line)
        if um:
            uninit_vars[um.group(1)] = lineno
        else:
            for vname in list(uninit_vars.keys()):
                if re.search(rf"&\s*mut\s+{re.escape(vname)}\b", line):
                    errors.append(f"{path}:{lineno}: borrowing uninitialized local '{vname}' (E0502)")
                    del uninit_vars[vname]
                elif re.search(rf"\b{re.escape(vname)}\s*=", line):
                    del uninit_vars[vname]

        if re.search(r"\bmatch\b", s) and "{" in s:
            mdepth = brace_depth + line.count("{") - line.count("}")
            match_depths.append(mdepth)
            if VALUE_MATCH_RE.search(line):
                expr_match_depths.append(mdepth)
            after_brace = line[line.find("{") + 1:]
            for am in MATCH_CONST_ARM_RE.finditer(after_brace):
                errors.append(f"{path}:{lineno}: match arm '{am.group(1)}' looks like a constant pattern (use if/else if)")
            if expr_match_depths and expr_match_depths[-1] == mdepth and re.search(r"=>\s*\{", after_brace):
                errors.append(f"{path}:{lineno}: value-position match arm must not use a block (E0021)")
        elif match_depths and brace_depth == match_depths[-1]:
            for am in MATCH_CONST_ARM_RE.finditer(line):
                errors.append(f"{path}:{lineno}: match arm '{am.group(1)}' looks like a constant pattern (use if/else if)")
            if expr_match_depths and brace_depth == expr_match_depths[-1] and re.search(r"=>\s*\{", line):
                errors.append(f"{path}:{lineno}: value-position match arm must not use a block (E0021)")

        opens = line.count("{")
        closes = line.count("}")
        if fn_depth is not None and closes > 0 and brace_depth + opens - closes == fn_depth:
            if fn_ret_nonunit and lineno > 1:
                prev = lines[lineno - 2].strip()
                if prev and not prev.endswith(";") and not prev.endswith("}") and not prev.startswith("return "):
                    errors.append(f"{path}:{lineno - 1}: possible missing explicit 'return' in non-unit function")
            fn_depth = None
            fn_without_unsafe = False
            fn_ret_nonunit = False
            uninit_vars = {}

        brace_depth += opens - closes
        while match_depths and brace_depth < match_depths[-1]:
            match_depths.pop()
        while expr_match_depths and brace_depth < expr_match_depths[-1]:
            expr_match_depths.pop()
    del in_match_depth


def find_pkg_root(path):
    cur = os.path.dirname(os.path.abspath(path))
    while cur and cur != os.path.dirname(cur):
        manifest = os.path.join(cur, "stave.toml")
        if os.path.isfile(manifest):
            return cur, manifest
        cur = os.path.dirname(cur)
    return None, None


def read_pkg_kind(manifest):
    if not manifest or not os.path.isfile(manifest):
        return None
    with open(manifest, "r", encoding="utf-8") as fh:
        for line in fh:
            m = re.match(r'\s*kind\s*=\s*"([^"]+)"', line)
            if m:
                return m.group(1)
    return None


def collect_pub_items(stv_path):
    if not os.path.isfile(stv_path):
        return set()
    items = set()
    with open(stv_path, "r", encoding="utf-8") as fh:
        for line in fh:
            m = re.match(r"\s*pub\s+(?:fn|const|struct|enum|trait)\s+([A-Za-z_][A-Za-z0-9_]*)", line)
            if m:
                items.add(m.group(1))
    return items


def check_manifest(manifest_path):
    errors = []
    pkg_dir = os.path.dirname(os.path.abspath(manifest_path))
    with open(manifest_path, "r", encoding="utf-8") as fh:
        text = fh.read()
    kind = None
    in_section = ""
    for lineno, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith(HASH_CHAR):
            errors.append(f"{manifest_path}:{lineno}: forbidden comment in stave.toml")
            continue
        sec_m = re.match(r"^\[([^\]]+)\]$", stripped)
        if sec_m:
            in_section = sec_m.group(1).strip()
            if in_section == "target.aarch64-none":
                errors.append(f"{manifest_path}:{lineno}: unknown target table [target.aarch64-none] (E1002)")
            continue
        km = re.match(r'^([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)$', stripped)
        if km:
            key = km.group(1)
            val = km.group(2).strip()
            if key == "kind" and not in_section:
                kval = re.match(r'^"([^"]+)"$', val)
                if kval:
                    kind = kval.group(1)
            if in_section.startswith("target.") and key in UNKNOWN_TOML_KEYS:
                errors.append(f"{manifest_path}:{lineno}: unknown manifest key '{key}' in [{in_section}] (E1002)")
            if in_section == "dependencies":
                pm = re.search(r'path\s*=\s*"([^"]+)"', val)
                if pm:
                    dep_dir = os.path.normpath(os.path.join(pkg_dir, pm.group(1)))
                    if not os.path.isfile(os.path.join(dep_dir, "stave.toml")):
                        errors.append(f"{manifest_path}:{lineno}: dependency '{key}' missing stave.toml at {pm.group(1)} (E1002)")
    if kind == "lib" and not os.path.isfile(os.path.join(pkg_dir, "src", "lib.stv")):
        errors.append(f"{manifest_path}:1: kind = \"lib\" missing required src/lib.stv root (E1002)")
    return errors


def check_bare_hal_imports(path, code, pkg_dir, errors):
    if not pkg_dir:
        return
    if not re.search(r"(?m)^\s*import\s+hal\s*;", code):
        return
    manifest = os.path.join(pkg_dir, "stave.toml")
    if not os.path.isfile(manifest):
        return
    hal_lib = None
    with open(manifest, "r", encoding="utf-8") as fh:
        for line in fh:
            pm = re.search(r'hal\s*=\s*\{[^}]*path\s*=\s*"([^"]+)"', line)
            if pm:
                hal_lib = os.path.normpath(os.path.join(pkg_dir, pm.group(1), "src", "lib.stv"))
                break
    if not hal_lib:
        return
    exports = collect_pub_items(hal_lib)
    for lineno, line in enumerate(code.splitlines(), 1):
        for m in re.finditer(r"\bhal\.([A-Za-z_][A-Za-z0-9_]*)\b", line):
            sym = m.group(1)
            if sym not in exports:
                errors.append(f"{path}:{lineno}: 'hal.{sym}' not exported by hal/src/lib.stv (no re-exports in Stave)")


def check_file(path):
    errors = []
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    pkg_dir, manifest = find_pkg_root(path)
    pkg_kind = read_pkg_kind(manifest)
    code = strip_strings_and_check_newlines(path, text, errors)
    check_comments_code(path, code, errors)
    check_balanced(path, code, errors)
    check_substrings_and_regexes(path, code, errors)
    check_qualified_variants(path, code, errors)
    check_struct_literals(path, code, errors)
    check_unsafe_obligations(path, text, code, errors)
    check_stave_v07_semantics(path, text, code, errors, pkg_kind)
    check_bare_hal_imports(path, code, pkg_dir, errors)
    return errors


def collect_targets(targets):
    stv_files = []
    toml_files = []
    for target in targets:
        if os.path.isfile(target):
            if target.endswith(".stv"):
                stv_files.append(target)
            elif os.path.basename(target) == "stave.toml":
                toml_files.append(target)
        elif os.path.isdir(target):
            for root, dirs, names in os.walk(target):
                dirs.sort()
                for name in sorted(names):
                    full = os.path.join(root, name)
                    if name.endswith(".stv"):
                        stv_files.append(full)
                    elif name == "stave.toml":
                        toml_files.append(full)
    return stv_files, toml_files


def main(argv):
    if len(argv) < 2:
        print("usage: lint_stave.py <dir-or-file> ...", file=sys.stderr)
        return 2
    stv_files, toml_files = collect_targets(argv[1:])
    all_errors = []
    for mf in toml_files:
        all_errors.extend(check_manifest(mf))
    for path in stv_files:
        all_errors.extend(check_file(path))
    for err in all_errors:
        print(err)
    print(f"lint_stave: checked {len(stv_files)} .stv file(s) and {len(toml_files)} manifest(s), {len(all_errors)} error(s)")
    return 0 if not all_errors else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
