import fnmatch
import getpass
import os
import re
import socket
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))

HASH_CHAR = chr(35)
SLASH_SLASH = "/" + "/"
BLOCK_OPEN = "/" + "*"
BLOCK_CLOSE = "*" + "/"
LEAN_LINE = "-" + "-"
LEAN_OPEN = "/" + "-"
TICK_FENCE = "`" * 3

FORBIDDEN_NAME_PATTERNS = (
    ".DS_Store",
    ".env",
    ".env.*",
    "*.pem",
    "*.key",
    "*.p12",
)

HOME_PATH_RE = re.compile(
    rb"(?:" + b"/U" + b"sers/|" + b"/h" + b"ome/|[A-Za-z]:\\+U" + rb"sers\\+)[A-Za-z0-9._-]+"
)
EMAIL_RE = re.compile(rb"[A-Za-z0-9][A-Za-z0-9._%+-]*@[A-Za-z0-9][A-Za-z0-9-]*(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}\b")
ALLOWED_EMAIL_RE = re.compile(
    rb"(?i)^(?:[A-Za-z0-9._%+-]+@(?:[A-Za-z0-9-]+\.)*example|[\w.+-]+@example\.(?:com|org|net)|[0-9]+\+[A-Za-z0-9-]+@users\.noreply\.github\.com)$"
)
SECRET_RES = (
    ("ghp_token", re.compile(rb"ghp_[A-Za-z0-9]{20,}")),
    ("github_pat", re.compile(rb"github_pat_[A-Za-z0-9_]{20,}")),
    ("aws_key", re.compile(rb"AKIA[0-9A-Z]{16}")),
    ("private_key", re.compile(rb"BEGIN [A-Z ]*PRIVATE KEY")),
)

CNSA2_RUNTIME_DIRS = (
    "boot",
    "kernel",
    "drivers",
    "linuxd",
    "mobile",
    "ui",
    "ux",
    "fs",
    "net",
    "shell",
    "dex",
    "android_shim",
    "security",
    "uitest",
    "app_stack",
    "platform",
    "pocket",
    "capstone",
    "vphone",
)

SOURCE_CHECK_EXTS = {".stv", ".lean", ".py", ".sh", ".toml", ".yaml", ".yml", ".S", ".ld", ".litmus", ".md"}

FORBIDDEN_CLASSICAL_CRYPTO_RE = re.compile(
    r"(?i)(?:"
    r"\bhashlib\s*\.\s*(?:new|sha1|sha224|sha256|sha3_224|sha3_256|md5|blake2[bs]?|shake_(?:128|256))\b|"
    r"\b(?:sha[-_ ]?256|sha[-_ ]?224|sha[-_ ]?1|md5)(?:_(?:compress|bytes|digest|init|update|final|hash|k|hmac))?\b|"
    r"\b(?:chacha20|poly1305)(?:_[a-z0-9_]+)?\b|"
    r"\b(?:x25519|ecdh|ecdsa|ed25519|eddsa|ffdhe[0-9]*)(?:_[a-z0-9_]+)?\b|"
    r"\brsa_(?:verify|sign|pkcs1|pss|encrypt|decrypt|oaep|keygen)[a-z0-9_]*\b|"
    r"\baes[-_ ]?(?:128|192|cbc)(?:[-_ ][a-z0-9_]+)?\b|"
    r"\bblake2[bs]?(?:_[a-z0-9_]+)?\b|"
    r"\bml[-_ ]?kem[-_ ]?(?:512|768)\b|"
    r"\bml[-_ ]?dsa[-_ ]?(?:44|65)\b|"
    r"\bslh[-_ ]?dsa(?:[-_ ][a-z0-9_]+)?\b|"
    r"\bapk_scheme_v[23](?:_id)?\b|"
    r"\b(?:es256|rs256|ps256)\b"
    r")"
)

HASH_COMMENT_EXTS = {".py", ".sh", ".toml", ".yaml", ".yml"}
C_STYLE_EXTS = {".stv", ".ld"}
ASM_STYLE_EXTS = {".S", ".litmus"}
LEADING_HASH_RE = re.compile(r"^\s*" + re.escape(HASH_CHAR))
LEADING_C_LINE_RE = re.compile(r"^\s*" + re.escape(SLASH_SLASH))
LEADING_C_BLOCK_RE = re.compile(r"^\s*" + re.escape(BLOCK_OPEN))
LEADING_MD_HASH_COMMENT_RE = re.compile(r"^\s*" + re.escape(HASH_CHAR) + r"\s")

MD_C_LANGS = {"stave", "stv", "rust", "c", "js", "ts", "ld"}
MD_LEAN_LANGS = {"lean", "lean4"}
MD_HASH_LANGS = {"python", "py", "sh", "bash", "zsh", "toml", "yaml", "yml"}
MD_ASM_LANGS = {"asm", "aarch64", "s"}

GENERIC_WORDS = {
    "root",
    "user",
    "admin",
    "runner",
    "ubuntu",
    "localhost",
    "debian",
    "olxnap",
}


def cmd_output(*args):
    try:
        res = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
        return res.stdout.strip()
    except OSError:
        return ""


def collect_local_names():
    if os.environ.get("CI"):
        return []
    candidates = {
        "user name": getpass.getuser(),
        "home base": os.path.basename(os.path.expanduser("~")),
        "host name": socket.gethostname().split(".")[0],
    }
    if sys.platform == "darwin":
        candidates["full name"] = cmd_output("id", "-F")
    patterns = []
    seen = set()
    for kind, raw in candidates.items():
        val = raw.strip()
        low = val.lower()
        if len(val) <= 3 or low in GENERIC_WORDS or low in seen:
            continue
        seen.add(low)
        pat = re.compile(rb"(?i)(?<![A-Za-z0-9])" + re.escape(val.encode("utf-8")) + rb"(?![A-Za-z0-9])")
        patterns.append((kind, pat))
    return patterns


def list_repo_files():
    res = subprocess.run(
        ["git", "ls-files", "-co", "--exclude-standard", "-z"],
        cwd=ROOT,
        capture_output=True,
        check=True,
    )
    items = [entry.decode("utf-8") for entry in res.stdout.split(b"\0") if entry]
    return sorted(set(items))


def strip_python_strings(text):
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in ('"', "'"):
            if text[i:i + 3] == ch * 3:
                delim = ch * 3
                out.append("   ")
                i += 3
                while i < n and text[i:i + 3] != delim:
                    if text[i] == "\\" and i + 1 < n:
                        out.append("\n" if text[i + 1] == "\n" else "  ")
                        i += 2
                        continue
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
                if i < n:
                    out.append("   ")
                    i += 3
                continue
            out.append(" ")
            i += 1
            while i < n and text[i] != ch:
                if text[i] == "\\" and i + 1 < n:
                    out.append("\n" if text[i + 1] == "\n" else "  ")
                    i += 2
                    continue
                if text[i] == "\n":
                    out.append("\n")
                    i += 1
                    break
                out.append(" ")
                i += 1
            if i < n and text[i] == ch:
                out.append(" ")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def strip_basic_strings(text, allow_single_char=True, backslash_escape=True):
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n and text[i] != '"':
                if backslash_escape and text[i] == "\\" and i + 1 < n:
                    out.append("\n" if text[i + 1] == "\n" else "  ")
                    i += 2
                    continue
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            if i < n:
                out.append(" ")
                i += 1
            continue
        if allow_single_char and ch == "'":
            if i + 2 < n and text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if i + 2 < n and text[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def strip_yaml_or_shell_strings(text):
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out.append("\n" if text[i + 1] == "\n" else "  ")
                    i += 2
                    continue
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            if i < n:
                out.append(" ")
                i += 1
            continue
        if ch == "'":
            out.append(" ")
            i += 1
            while i < n:
                if text[i] == "'":
                    if i + 1 < n and text[i + 1] == "'":
                        out.append("  ")
                        i += 2
                        continue
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def check_lean_comments(rel, text, errors):
    cleaned = strip_basic_strings(text, allow_single_char=True, backslash_escape=True)
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if LEAN_LINE in line or LEAN_OPEN in line:
            errors.append(f"{rel}:{lineno}: forbidden Lean comment marker")


def check_c_comments(rel, text, errors):
    cleaned = strip_basic_strings(text, allow_single_char=True, backslash_escape=True)
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if SLASH_SLASH in line or BLOCK_OPEN in line or BLOCK_CLOSE in line:
            errors.append(f"{rel}:{lineno}: forbidden C-style comment marker")


def check_asm_comments(rel, text, errors):
    cleaned = strip_basic_strings(text, allow_single_char=True, backslash_escape=True)
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if SLASH_SLASH in line or BLOCK_OPEN in line or BLOCK_CLOSE in line or LEADING_HASH_RE.match(line):
            errors.append(f"{rel}:{lineno}: forbidden assembly comment marker")


def check_hash_comments(rel, text, ext, errors):
    if ext == ".py":
        cleaned = strip_python_strings(text)
    elif ext in {".yaml", ".yml", ".sh", ".toml"}:
        cleaned = strip_yaml_or_shell_strings(text)
    else:
        cleaned = text
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if HASH_CHAR in line:
            errors.append(f"{rel}:{lineno}: forbidden hash comment marker")


def check_markdown_fences(rel, text, errors):
    lines = text.splitlines()
    in_fence = False
    fence_len = 0
    lang = ""
    block_start = 0
    block_lines = []
    for lineno, line in enumerate(lines, 1):
        stripped = line.lstrip()
        if not in_fence:
            if stripped.startswith(TICK_FENCE):
                n_ticks = len(stripped) - len(stripped.lstrip("`"))
                if n_ticks >= 3:
                    in_fence = True
                    fence_len = n_ticks
                    lang = stripped[n_ticks:].strip().split()[0].lower() if stripped[n_ticks:].strip() else ""
                    block_start = lineno
                    block_lines = []
            continue
        if stripped.startswith("`" * fence_len) and stripped[fence_len:].strip() == "":
            content = "\n".join(block_lines)
            if lang in MD_C_LANGS:
                cleaned = strip_basic_strings(content, allow_single_char=True, backslash_escape=True)
                for off, bl in enumerate(cleaned.splitlines(), 1):
                    if SLASH_SLASH in bl or BLOCK_OPEN in bl or BLOCK_CLOSE in bl:
                        errors.append(f"{rel}:{block_start + off}: forbidden comment inside {lang} fence")
            elif lang in MD_LEAN_LANGS:
                cleaned = strip_basic_strings(content, allow_single_char=True, backslash_escape=True)
                for off, bl in enumerate(cleaned.splitlines(), 1):
                    if LEAN_LINE in bl or LEAN_OPEN in bl:
                        errors.append(f"{rel}:{block_start + off}: forbidden comment inside {lang} fence")
            elif lang in MD_HASH_LANGS:
                if lang in {"python", "py"}:
                    cleaned = strip_python_strings(content)
                    for off, bl in enumerate(cleaned.splitlines(), 1):
                        if HASH_CHAR in bl:
                            errors.append(f"{rel}:{block_start + off}: forbidden comment inside {lang} fence")
                else:
                    in_asm_heredoc = ""
                    for off, raw_bl in enumerate(block_lines, 1):
                        if in_asm_heredoc:
                            if raw_bl.strip() == in_asm_heredoc:
                                in_asm_heredoc = ""
                                continue
                            cleaned_asm = strip_basic_strings(raw_bl, allow_single_char=True, backslash_escape=True)
                            if SLASH_SLASH in cleaned_asm or BLOCK_OPEN in cleaned_asm or BLOCK_CLOSE in cleaned_asm or LEADING_HASH_RE.match(cleaned_asm):
                                errors.append(f"{rel}:{block_start + off}: forbidden comment inside {lang} asm heredoc")
                            continue
                        cleaned_sh = strip_yaml_or_shell_strings(raw_bl)
                        if HASH_CHAR in cleaned_sh:
                            errors.append(f"{rel}:{block_start + off}: forbidden comment inside {lang} fence")
                        hd = re.search(r"<<-?\s*['\"]?([A-Za-z0-9_]+)['\"]?", raw_bl)
                        if hd and hd.group(1).upper() in {"ASM", "S"}:
                            in_asm_heredoc = hd.group(1)
            elif lang in MD_ASM_LANGS:
                cleaned = strip_basic_strings(content, allow_single_char=True, backslash_escape=True)
                for off, bl in enumerate(cleaned.splitlines(), 1):
                    if SLASH_SLASH in bl or BLOCK_OPEN in bl or BLOCK_CLOSE in bl or LEADING_HASH_RE.match(bl):
                        errors.append(f"{rel}:{block_start + off}: forbidden comment inside {lang} fence")
            elif lang not in {"text", "txt", "markdown", "md", "ebnf", "diff", "mermaid", "console", "output"}:
                for off, bl in enumerate(block_lines, 1):
                    if LEADING_C_LINE_RE.match(bl) or LEADING_C_BLOCK_RE.match(bl) or LEADING_MD_HASH_COMMENT_RE.match(bl):
                        errors.append(f"{rel}:{block_start + off}: forbidden comment line inside fenced block")
            in_fence = False
            fence_len = 0
            lang = ""
            block_lines = []
        else:
            block_lines.append(line)


FORBIDDEN_UNSAFE_RE = re.compile(r"\bunsafe\b")
FORBIDDEN_INTRINSICS_IMPORT_RE = re.compile(
    r"\bimport\s+(?:hal\s*\.\s*(?:intrinsics\b|\{[^}]*\bintrinsics\b[^}]*\}|\*)|\.?\s*intrinsics\b)"
)
FORBIDDEN_INTRINSICS_REF_RE = re.compile(r"\bhal\s*\.\s*intrinsics\b")
WITHOUT_CLAUSE_RE = re.compile(r"\bwithout\s*\([^)]*\)")
HAL_SRC_STV_RE = re.compile(r"^kernel/hal/src/[^/]+\.stv$")


def _blank_preserving_newlines(match):
    return "".join("\n" if ch == "\n" else " " for ch in match.group(0))


def check_b3_unsafe_gate(rel, text, errors):
    norm_rel = rel.replace("\\", "/")
    if HAL_SRC_STV_RE.fullmatch(norm_rel):
        return
    cleaned = strip_basic_strings(text, allow_single_char=True, backslash_escape=True)
    cleaned = WITHOUT_CLAUSE_RE.sub(_blank_preserving_newlines, cleaned)
    for m in FORBIDDEN_UNSAFE_RE.finditer(cleaned):
        lineno = cleaned.count("\n", 0, m.start()) + 1
        errors.append(f"{rel}:{lineno}: B3 gate forbids 'unsafe' outside kernel/hal/src/*.stv")
    for m in FORBIDDEN_INTRINSICS_IMPORT_RE.finditer(cleaned):
        lineno = cleaned.count("\n", 0, m.start()) + 1
        errors.append(f"{rel}:{lineno}: B3 gate forbids importing hal.intrinsics outside kernel/hal/src/*.stv")
    for m in FORBIDDEN_INTRINSICS_REF_RE.finditer(cleaned):
        lineno = cleaned.count("\n", 0, m.start()) + 1
        errors.append(f"{rel}:{lineno}: B3 gate forbids referencing hal.intrinsics outside kernel/hal/src/*.stv")


def check_boot_budget():
    boot_s = os.path.join(ROOT, "boot", "boot.S")
    vectors_s = os.path.join(ROOT, "boot", "vectors.S")
    with open(boot_s, "r", encoding="utf-8") as f:
        b_lines = sum(1 for _ in f)
    with open(vectors_s, "r", encoding="utf-8") as f:
        v_lines = sum(1 for _ in f)
    return b_lines + v_lines


def main():
    files = list_repo_files()
    local_names = collect_local_names()
    file_errors = []
    pii_errors = []
    secret_errors = []
    comment_errors = []
    cnsa2_errors = []
    unsafe_errors = []

    for rel in files:
        base = os.path.basename(rel)
        for pat in FORBIDDEN_NAME_PATTERNS:
            if fnmatch.fnmatch(base, pat):
                file_errors.append(f"{rel}: forbidden filename pattern {pat}")

        full = os.path.join(ROOT, rel)
        if not os.path.isfile(full) or os.path.islink(full):
            continue

        rel_b = rel.encode("utf-8")
        for kind, pat in local_names:
            if pat.search(rel_b):
                pii_errors.append(f"{rel}: local {kind} in path")

        with open(full, "rb") as f:
            data = f.read()

        for m in HOME_PATH_RE.finditer(data):
            pii_errors.append(f"{rel}: home path {m.group(0).decode('utf-8', errors='replace')}")

        for m in EMAIL_RE.finditer(data):
            addr = m.group(0)
            if not ALLOWED_EMAIL_RE.match(addr):
                pii_errors.append(f"{rel}: disallowed email {addr.decode('utf-8', errors='replace')}")

        for kind, pat in local_names:
            if pat.search(data):
                pii_errors.append(f"{rel}: local {kind} in content")

        for label, pat in SECRET_RES:
            if pat.search(data):
                secret_errors.append(f"{rel}: secret pattern {label}")

        _, ext = os.path.splitext(base)
        if b"\0" in data[:8192] and ext not in SOURCE_CHECK_EXTS and base != ".gitignore":
            continue

        text = data.decode("utf-8", errors="replace")
        if base == ".gitignore" or ext in HASH_COMMENT_EXTS:
            check_hash_comments(rel, text, ext, comment_errors)
        elif ext in C_STYLE_EXTS:
            check_c_comments(rel, text, comment_errors)
        elif ext in ASM_STYLE_EXTS:
            check_asm_comments(rel, text, comment_errors)
        elif ext == ".lean":
            check_lean_comments(rel, text, comment_errors)
        elif ext == ".md":
            check_markdown_fences(rel, text, comment_errors)

        if ext == ".stv":
            check_b3_unsafe_gate(rel, text, unsafe_errors)

        top_dir = rel.split("/", 1)[0]
        if top_dir in CNSA2_RUNTIME_DIRS:
            for m in FORBIDDEN_CLASSICAL_CRYPTO_RE.finditer(text):
                lineno = text.count("\n", 0, m.start()) + 1
                token = " ".join(m.group(0).split())
                cnsa2_errors.append(f"{rel}:{lineno}: forbidden classical crypto identifier '{token}'")

    boot_lines = check_boot_budget()
    boot_ok = boot_lines < 450
    if not boot_ok:
        file_errors.append(f"boot/boot.S + boot/vectors.S = {boot_lines} lines (must be < 450)")

    for err in file_errors + pii_errors + secret_errors + comment_errors + cnsa2_errors + unsafe_errors:
        print(f"FAIL: {err}")

    ok = not (file_errors or pii_errors or secret_errors or comment_errors or cnsa2_errors or unsafe_errors)
    status = "PASS" if ok else "FAIL"
    print(
        f"check_repo_hygiene: files={len(files)} "
        f"file_errors={len(file_errors)} "
        f"pii_errors={len(pii_errors)} "
        f"secret_errors={len(secret_errors)} "
        f"comment_errors={len(comment_errors)} "
        f"cnsa2_errors={len(cnsa2_errors)} "
        f"unsafe_errors={len(unsafe_errors)} "
        f"boot_lines={boot_lines}/450 {status}"
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
