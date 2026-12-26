import hashlib
import hmac
import os
import re
import subprocess
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
KEYSTORE_STV = os.path.join(REPO_ROOT, "security", "keystore_crypto", "src", "lib.stv")
TLS13_STV = os.path.join(REPO_ROOT, "security", "tls13", "src", "lib.stv")
LOCAL_STV = os.path.join(REPO_ROOT, "security", "local_pkg_perm", "src", "lib.stv")
VBA_STV = os.path.join(REPO_ROOT, "platform", "verified_boot_auth", "src", "lib.stv")
LEAN_DIR = os.path.join(REPO_ROOT, "formal-security", "BraceSec")

MASK8 = 0xFF
MASK16 = 0xFFFF
MASK32 = 0xFFFFFFFF
MASK64 = 0xFFFFFFFFFFFFFFFF

HASH_CH = chr(35)
SLASH2 = "/" + "/"
BOPEN = "/" + "*"
BCLOSE = "*" + "/"
DASHDASH = "-" + "-"
LOPEN = "/" + "-"

FORBIDDEN_CLASSICAL_TOKENS = [
    "sha256_compress",
    "sha256_bytes",
    "sha256_digest",
    "SHA256_K",
    "chacha20_",
    "poly1305_",
    "x25519_",
    "ed25519_verify",
    "LOCAL_DEV_ED25519_SCHEME_ID",
    "APK_SCHEME_V2_ID",
    "APK_SCHEME_V3_ID",
]


def u8(x):
    return int(x) & MASK8


def u16(x):
    return int(x) & MASK16


def u32(x):
    return int(x) & MASK32


def u64(x):
    return int(x) & MASK64


def usize(x):
    if type(x) is StvPtr:
        return x.addr
    return int(x) & MASK64


def i32(x):
    v = int(x) & MASK32
    return v - 0x100000000 if v >= 0x80000000 else v


def i64(x):
    v = int(x) & MASK64
    return v - 0x10000000000000000 if v >= 0x8000000000000000 else v


def stv_barriers_compiler_fence():
    return None


def stv_barriers_dsb_ish():
    return None


def stv_barriers_dc_civac_ref(_target, _line_bytes):
    return None


def stv_div(a, b):
    if (a < 0) ^ (b < 0):
        return -divmod(-a, -b if b < 0 else b)[0] if a < 0 else -divmod(a, -b)[0]
    return divmod(a, b)[0]


def stv_mod(a, b):
    return a - stv_div(a, b) * b


def cast_val(x, ty):
    if ty == "u8":
        return u8(x)
    if ty == "u16":
        return u16(x)
    if ty == "u32":
        return u32(x)
    if ty == "u64":
        return u64(x)
    if ty == "usize":
        return usize(x)
    if ty == "i32":
        return i32(x)
    if ty == "i64":
        return i64(x)
    return int(x)


class StvPtr:
    __slots__ = ("target", "idx", "ty", "addr")

    def __init__(self, target, idx, ty, addr):
        self.target = target
        self.idx = idx
        self.ty = ty
        self.addr = addr

    def __int__(self):
        return self.addr

    def __and__(self, other):
        return self.addr & other


_STV_PTR_NEXT = 0x10000000
_STV_PTR_REG = {}


def stv_mk_ptr(target, idx, ty):
    global _STV_PTR_NEXT
    _STV_PTR_NEXT += 0x1000
    addr = _STV_PTR_NEXT
    if len(_STV_PTR_REG) > 8192:
        _STV_PTR_REG.clear()
    _STV_PTR_REG[addr] = StvPtr(target, idx, ty, addr)
    return StvPtr(target, idx, ty, addr)


def _zero_stv_val(val):
    if type(val) is list:
        for i in range(len(val)):
            if type(val[i]) is int:
                val[i] = 0
            elif type(val[i]) is bool:
                val[i] = False
            else:
                _zero_stv_val(val[i])
    elif type(val) is StvStruct:
        for k, v in list(val.items()):
            if type(v) is int:
                val[k] = 0
            elif type(v) is bool:
                val[k] = False
            else:
                _zero_stv_val(v)


def stv_hw_scrub_raw_range_checked(base, off, byte_len):
    ptr = _STV_PTR_REG.get(int(base))
    if ptr is None:
        return StvVariant("Result", "Ok", None)
    tgt = ptr.target
    if type(tgt) is StvRef:
        cur = tgt.get()
        if type(cur) is list or type(cur) is StvStruct:
            _zero_stv_val(cur)
        elif type(cur) is int:
            tgt.set(0)
        elif type(cur) is bool:
            tgt.set(False)
    elif type(tgt) is StvMutSlice:
        for i in range(len(tgt)):
            tgt[i] = 0
    elif type(tgt) is list:
        if ptr.idx is not None:
            step = 4 if ("i32" in ptr.ty or "u32" in ptr.ty) else (8 if ("u64" in ptr.ty or "i64" in ptr.ty) else 1)
            start = int(ptr.idx) + divmod(int(off), step)[0]
            cnt = max(1, divmod(int(byte_len), step)[0])
            end = min(len(tgt), start + cnt)
            for i in range(start, end):
                if type(tgt[i]) is int:
                    tgt[i] = 0
                else:
                    _zero_stv_val(tgt[i])
        else:
            _zero_stv_val(tgt)
    elif type(tgt) is StvStruct:
        _zero_stv_val(tgt)
    return StvVariant("Result", "Ok", None)


class StvMutSlice:
    __slots__ = ("base", "start", "end")

    def __init__(self, base, start, end):
        self.base = base.get() if type(base) is StvRef else base
        self.start = int(start)
        self.end = int(end)

    def __len__(self):
        return max(0, self.end - self.start)

    def __getitem__(self, idx):
        if isinstance(idx, slice):
            s = 0 if idx.start is None else idx.start
            e = len(self) if idx.stop is None else idx.stop
            return [self.base[self.start + i] for i in range(s, e)]
        return self.base[self.start + idx]

    def __setitem__(self, idx, val):
        self.base[self.start + idx] = val

    def __iter__(self):
        for i in range(self.start, self.end):
            yield self.base[i]

    def __eq__(self, other):
        return list(self) == list(other)


class StvModuleProxy:
    def __init__(self, ns):
        self._ns = ns

    def __getattr__(self, name):
        return self._ns[name]


class StvRef:
    __slots__ = ("getter", "setter")

    def __init__(self, getter, setter):
        self.getter = getter
        self.setter = setter

    def get(self):
        return self.getter()

    def set(self, v):
        self.setter(v)


class StvStruct(dict):
    def __getattr__(self, name):
        return self[name]

    def __setattr__(self, name, value):
        self[name] = value


class StvVariant:
    __slots__ = ("enum_name", "tag", "value")

    def __init__(self, enum_name, tag, value=None):
        self.enum_name = enum_name
        self.tag = tag
        self.value = value

    def __eq__(self, other):
        return (
            isinstance(other, StvVariant)
            and self.enum_name == other.enum_name
            and self.tag == other.tag
            and self.value == other.value
        )

    def __repr__(self):
        if self.value is None:
            return f"{self.enum_name}.{self.tag}"
        return f"{self.enum_name}.{self.tag}({self.value!r})"


class StvEnum:
    def __init__(self, name):
        self.name = name

    def __getattr__(self, tag):
        if self.name == "Option" and tag == "Some":
            return lambda val=None: StvVariant(self.name, tag, val)
        if self.name == "Result" and tag in ("Ok", "Err"):
            return lambda val=None: StvVariant(self.name, tag, val)
        return StvVariant(self.name, tag, None)


def clone_val(v):
    t = type(v)
    if t is int or t is bool or v is None or t is StvVariant:
        return v
    if t is list:
        if not v:
            return []
        if type(v[0]) is int:
            return v.copy()
        return [clone_val(x) for x in v]
    if t is StvStruct:
        return StvStruct({k: clone_val(x) for k, x in v.items()})
    if t is StvMutSlice:
        return [clone_val(x) for x in v]
    return v


TOKEN_SPEC = [
    ("WS", r"[ \t\r\n]+"),
    ("STR", r'"(?:\\.|[^"\\])*"'),
    ("HEX", r"0x[0-9a-fA-F_]+(?:u8|u16|u32|u64|usize|i8|i16|i32|i64|isize)?"),
    ("INT", r"[0-9][0-9_]*(?:u8|u16|u32|u64|usize|i8|i16|i32|i64|isize)?"),
    ("OP3", r"as%|<<|>>|==|!=|<=|>=|&&|\|\||=>|->|\.\.|::|\+%|-%|\*%|\.\{"),
    ("IDENT", r"[A-Za-z_][A-Za-z0-9_]*"),
    ("OP1", r"[{}()\[\],;:.=+\-*&/%|^~!<>]"),
]
TOKEN_RE = re.compile("|".join(f"(?P<{name}>{pat})" for name, pat in TOKEN_SPEC))


def tokenize(src):
    tokens = []
    pos = 0
    n = len(src)
    while pos < n:
        m = TOKEN_RE.match(src, pos)
        if not m:
            raise SyntaxError(f"Unexpected char at {pos}: {src[pos:pos+24]!r}")
        kind = m.lastgroup
        val = m.group()
        if kind != "WS":
            tokens.append((kind, val))
        pos = m.end()
    return tokens


def parse_int_lit(tok):
    m = re.match(r"^(0x[0-9a-fA-F_]+|[0-9][0-9_]*)(u8|u16|u32|u64|usize|i8|i16|i32|i64|isize)?$", tok)
    raw = m.group(1).replace("_", "")
    suf = m.group(2)
    val = int(raw, 16) if raw.startswith("0x") else int(raw, 10)
    return val, suf


class Parser:
    def __init__(self, tokens):
        self.toks = tokens
        self.i = 0

    def peek(self, k=0):
        idx = self.i + k
        return self.toks[idx] if idx < len(self.toks) else ("EOF", "")

    def next(self):
        t = self.peek(0)
        self.i += 1
        return t

    def match(self, val):
        if self.peek()[1] == val:
            self.i += 1
            return True
        return False

    def expect(self, val):
        t = self.next()
        if t[1] != val:
            raise SyntaxError(f"Expected {val!r}, got {t!r} near {self.toks[max(0,self.i-4):self.i+4]}")
        return t

    def parse_type(self):
        parts = []
        if self.match("*"):
            parts.append("*")
            if self.match("const"):
                parts.append("const ")
            elif self.match("mut"):
                parts.append("mut ")
            parts.append(self.parse_type())
            return "".join(parts)
        if self.match("&"):
            parts.append("&")
            if self.match("mut"):
                parts.append("mut ")
        if self.match("["):
            parts.append("[")
            parts.append(self.parse_type())
            if self.match(";"):
                parts.append(";")
                parts.append(self.next()[1])
            self.expect("]")
            parts.append("]")
            return "".join(parts)
        if self.match("("):
            if self.match(")"):
                return "()"
            inner = [self.parse_type()]
            while self.match(","):
                inner.append(self.parse_type())
            self.expect(")")
            return "(" + ",".join(inner) + ")"
        parts.append(self.next()[1])
        if self.match("<"):
            depth = 1
            parts.append("<")
            while depth > 0:
                t = self.next()[1]
                parts.append(t)
                if t == "<":
                    depth += 1
                elif t == ">":
                    depth -= 1
        return "".join(parts)

    def parse_module(self):
        consts = {}
        fns = {}
        structs = {}
        while self.peek()[0] != "EOF":
            if self.peek()[1] == "import":
                while not self.match(";"):
                    self.next()
                continue
            pub = self.match("pub")
            kw = self.peek()[1]
            if kw == "const":
                self.next()
                name = self.next()[1]
                self.expect(":")
                ty = self.parse_type()
                self.expect("=")
                expr = self.parse_expr()
                self.expect(";")
                consts[name] = (ty, expr)
            elif kw == "struct":
                self.next()
                name = self.next()[1]
                self.expect("{")
                fields = []
                while not self.match("}"):
                    self.match("pub")
                    fname = self.next()[1]
                    self.expect(":")
                    fty = self.parse_type()
                    fields.append((fname, fty))
                    self.match(",")
                structs[name] = fields
            elif kw in ("enum", "impl", "extern"):
                while not self.match("{"):
                    self.next()
                depth = 1
                while depth > 0:
                    t = self.next()[1]
                    if t == "{":
                        depth += 1
                    elif t == "}":
                        depth -= 1
            elif kw == "unsafe":
                self.next()
                if self.peek()[1] == "(":
                    depth = 0
                    while True:
                        t = self.next()[1]
                        if t == "(":
                            depth += 1
                        elif t == ")":
                            depth -= 1
                            if depth == 0:
                                break
                continue
            elif kw == "fn":
                self.next()
                name = self.next()[1]
                self.expect("(")
                params = []
                while not self.match(")"):
                    pname = self.next()[1]
                    self.expect(":")
                    pty = self.parse_type()
                    params.append((pname, pty))
                    self.match(",")
                ret_ty = "()"
                if self.match("->"):
                    ret_ty = self.parse_type()
                body = self.parse_block()
                fns[name] = (params, ret_ty, body, pub)
            else:
                self.next()
        return consts, fns, structs

    def parse_block(self):
        self.expect("{")
        stmts = []
        while not self.match("}"):
            stmts.append(self.parse_stmt())
        return stmts

    def parse_stmt(self):
        kw = self.peek()[1]
        if kw == "let":
            self.next()
            if self.peek()[1] in ("Option", "Result") and self.peek(1)[1] == ".":
                pat_enum = self.next()[1]
                self.expect(".")
                pat_var = self.next()[1]
                self.expect("(")
                bind = self.next()[1]
                self.expect(")")
                self.expect("=")
                expr = self.parse_expr()
                self.expect("else")
                else_blk = self.parse_block()
                self.expect(";")
                return ("let_else", pat_enum, pat_var, bind, expr, else_blk)
            is_mut = self.match("mut")
            name = self.next()[1]
            ty = None
            if self.match(":"):
                ty = self.parse_type()
            self.expect("=")
            expr = self.parse_expr()
            self.expect(";")
            return ("let", name, ty, expr, is_mut)
        if kw == "return":
            self.next()
            if self.match(";"):
                return ("return", None)
            expr = self.parse_expr()
            self.expect(";")
            return ("return", expr)
        if kw == "while":
            self.next()
            cond = self.parse_expr()
            body = self.parse_block()
            return ("while", cond, body)
        if kw == "if":
            return self.parse_if_stmt()
        if kw == "match":
            self.next()
            scrut = self.parse_expr()
            self.expect("{")
            arms = []
            while not self.match("}"):
                pat = self.parse_pat()
                self.expect("=>")
                if self.peek()[1] == "{":
                    body = self.parse_block()
                else:
                    e = self.parse_expr()
                    self.match(",")
                    body = [("expr", e)]
                self.match(",")
                arms.append((pat, body))
            return ("match", scrut, arms)
        if kw == "unsafe":
            self.next()
            if self.peek()[1] == "(":
                depth = 0
                while True:
                    t = self.next()[1]
                    if t == "(":
                        depth += 1
                    elif t == ")":
                        depth -= 1
                        if depth == 0:
                            break
            blk = self.parse_block()
            return ("block", blk)
        lhs = self.parse_expr()
        if self.match("="):
            rhs = self.parse_expr()
            self.expect(";")
            return ("assign", lhs, rhs)
        self.expect(";")
        return ("expr", lhs)

    def parse_if_stmt(self):
        self.expect("if")
        cond = self.parse_expr()
        then_blk = self.parse_block()
        else_blk = []
        if self.match("else"):
            if self.peek()[1] == "if":
                else_blk = [self.parse_if_stmt()]
            else:
                else_blk = self.parse_block()
        return ("if", cond, then_blk, else_blk)

    def parse_pat(self):
        t = self.next()[1]
        if t == "_":
            return ("wild",)
        if self.match("."):
            var = self.next()[1]
            bind = None
            if self.match("("):
                bind = self.next()[1]
                self.expect(")")
            return ("variant", t, var, bind)
        return ("ident", t)

    def parse_expr(self):
        return self.parse_if_expr()

    def parse_if_expr(self):
        if self.peek()[1] == "if":
            self.next()
            cond = self.parse_or()
            self.expect("then")
            then_e = self.parse_expr()
            self.expect("else")
            else_e = self.parse_expr()
            return ("if_expr", cond, then_e, else_e)
        return self.parse_or()

    def parse_or(self):
        e = self.parse_and()
        while self.match("||"):
            e = ("bin", "||", e, self.parse_and())
        return e

    def parse_and(self):
        e = self.parse_eq()
        while self.match("&&"):
            e = ("bin", "&&", e, self.parse_eq())
        return e

    def parse_eq(self):
        e = self.parse_cmp()
        while self.peek()[1] in ("==", "!="):
            op = self.next()[1]
            e = ("bin", op, e, self.parse_cmp())
        return e

    def parse_cmp(self):
        e = self.parse_bitor()
        while self.peek()[1] in ("<", "<=", ">", ">="):
            op = self.next()[1]
            e = ("bin", op, e, self.parse_bitor())
        return e

    def parse_bitor(self):
        e = self.parse_bitxor()
        while self.match("|"):
            e = ("bin", "|", e, self.parse_bitxor())
        return e

    def parse_bitxor(self):
        e = self.parse_bitand()
        while self.match("^"):
            e = ("bin", "^", e, self.parse_bitand())
        return e

    def parse_bitand(self):
        e = self.parse_shift()
        while self.match("&"):
            e = ("bin", "&", e, self.parse_shift())
        return e

    def parse_shift(self):
        e = self.parse_add()
        while self.peek()[1] in ("<<", ">>"):
            op = self.next()[1]
            e = ("bin", op, e, self.parse_add())
        return e

    def parse_add(self):
        e = self.parse_mul()
        while self.peek()[1] in ("+", "-", "+%", "-%"):
            op = self.next()[1]
            e = ("bin", op, e, self.parse_mul())
        return e

    def parse_mul(self):
        e = self.parse_cast()
        while self.peek()[1] in ("*", "/", "%", "*%"):
            op = self.next()[1]
            e = ("bin", op, e, self.parse_cast())
        return e

    def parse_cast(self):
        e = self.parse_unary()
        while self.peek()[1] in ("as", "as%"):
            op = self.next()[1]
            ty = self.parse_type()
            e = ("cast", op, e, ty)
        return e

    def parse_unary(self):
        if self.match("&"):
            is_mut = self.match("mut")
            return ("ref", is_mut, self.parse_unary())
        if self.match("*"):
            return ("deref", self.parse_unary())
        if self.match("!"):
            return ("un", "!", self.parse_unary())
        if self.match("~"):
            return ("un", "~", self.parse_unary())
        if self.match("-"):
            return ("un", "-", self.parse_unary())
        return self.parse_postfix()

    def parse_postfix(self):
        e = self.parse_primary()
        while True:
            if e == ("var", "size_of") and self.match("::"):
                self.expect("<")
                ty = self.parse_type()
                self.expect(">")
                self.expect("(")
                self.expect(")")
                e = ("size_of", ty)
            elif self.match("("):
                args = []
                while not self.match(")"):
                    args.append(self.parse_expr())
                    self.match(",")
                e = ("call", e, args)
            elif self.match("["):
                idx = self.parse_expr()
                if self.match(".."):
                    end = self.parse_expr()
                    self.expect("]")
                    e = ("slice", e, idx, end)
                else:
                    self.expect("]")
                    e = ("index", e, idx)
            elif self.match("."):
                field = self.next()[1]
                e = ("field", e, field)
            else:
                break
        return e

    def parse_primary(self):
        kind, val = self.peek()
        if kind in ("INT", "HEX"):
            self.next()
            v, suf = parse_int_lit(val)
            return ("int", v, suf)
        if val == "true":
            self.next()
            return ("bool", True)
        if val == "false":
            self.next()
            return ("bool", False)
        if val == "(":
            self.next()
            if self.match(")"):
                return ("unit",)
            e = self.parse_expr()
            self.expect(")")
            return e
        if val == "[":
            self.next()
            if self.match("]"):
                return ("arr", [])
            first = self.parse_expr()
            if self.match(";"):
                cnt = self.parse_expr()
                self.expect("]")
                return ("arr_rep", first, cnt)
            items = [first]
            while self.match(","):
                if self.peek()[1] == "]":
                    break
                items.append(self.parse_expr())
            self.expect("]")
            return ("arr", items)
        if kind == "IDENT":
            self.next()
            if self.match(".{"):
                fields = []
                while not self.match("}"):
                    fname = self.next()[1]
                    self.expect(":")
                    fexpr = self.parse_expr()
                    fields.append((fname, fexpr))
                    self.match(",")
                return ("struct", val, fields)
            return ("var", val)
        raise SyntaxError(f"Unexpected token {(kind, val)!r} near {self.toks[max(0,self.i-4):self.i+4]}")


class CompiledStvModule:
    def __init__(self, src, imports=None):
        toks = tokenize(src)
        self.const_defs, self.fns, self.structs = Parser(toks).parse_module()
        self.imported_mods = set((imports or {}).keys())
        self.enums = {
            "Option": StvEnum("Option"),
            "Result": StvEnum("Result"),
            "KeyError": StvEnum("KeyError"),
            "TlsError": StvEnum("TlsError"),
            "LocalSecError": StvEnum("LocalSecError"),
        }
        self.ns = {
            "u8": u8, "u16": u16, "u32": u32, "u64": u64, "usize": usize,
            "i32": i32, "i64": i64,
            "stv_div": stv_div, "stv_mod": stv_mod,
            "cast_val": cast_val, "clone_val": clone_val,
            "StvRef": StvRef, "StvStruct": StvStruct, "StvVariant": StvVariant,
            "StvMutSlice": StvMutSlice, "stv_mk_ptr": stv_mk_ptr,
            "barriers": type("B", (), {
                "compiler_fence": staticmethod(stv_barriers_compiler_fence),
                "dsb_ish": staticmethod(stv_barriers_dsb_ish),
                "dc_civac_ref": staticmethod(stv_barriers_dc_civac_ref),
            })(),
            "hw_state": type("HW", (), {
                "scrub_raw_range_checked": staticmethod(stv_hw_scrub_raw_range_checked),
            })(),
            "__set_ref": self._set_ref,
            "__set_idx": self._set_idx,
            "__set_fld": self._set_fld,
            "__get_ref": self._get_ref,
            "__res": self._res,
            "__mkref_idx": self._mkref_idx,
            "__mkref_fld": self._mkref_fld,
            "__match_var": self._match_var,
        }
        for mod_name, mod_obj in (imports or {}).items():
            self.ns[mod_name] = StvModuleProxy(mod_obj.ns)
        self.ns.update(self.enums)
        self.consts = {}
        self.fn_ret_tys = {n: r for n, (_p, r, _b, _pub) in self.fns.items()}
        self.const_tys = {n: t for n, (t, _e) in self.const_defs.items()}
        lines = []
        for cname, (_cty, cexpr) in self.const_defs.items():
            lines.append(f"{cname} = {self._emit_expr(cexpr, {})}")
        for fname, (params, _ret_ty, body, _pub) in self.fns.items():
            lines.extend(self._emit_fn(fname, params, body))
        code = "\n".join(lines)
        exec(compile(code, "<stv>", "exec"), self.ns)
        for cname in self.const_defs:
            self.consts[cname] = self.ns[cname]

    def call(self, fn_name, args):
        return self.ns[fn_name](*args)

    @staticmethod
    def _res(x):
        return x.get() if type(x) is StvRef else x

    @staticmethod
    def _get_ref(x):
        return x.get() if type(x) is StvRef else x

    @staticmethod
    def _set_ref(x, v):
        if type(x) is list and type(v) is list:
            x[:] = clone_val(v)
        else:
            x.set(clone_val(v))

    @staticmethod
    def _set_idx(obj, idx, v):
        (obj.get() if type(obj) is StvRef else obj)[idx] = clone_val(v)

    @staticmethod
    def _set_fld(obj, fld, v):
        (obj.get() if type(obj) is StvRef else obj)[fld] = clone_val(v)

    @staticmethod
    def _mkref_idx(obj_fn, idx_val):
        return StvRef(
            lambda: CompiledStvModule._res(obj_fn())[idx_val],
            lambda v: CompiledStvModule._res(obj_fn()).__setitem__(idx_val, v),
        )

    @staticmethod
    def _mkref_fld(obj_fn, fld):
        return StvRef(
            lambda: CompiledStvModule._res(obj_fn())[fld],
            lambda v: CompiledStvModule._res(obj_fn()).__setitem__(fld, v),
        )

    @staticmethod
    def _match_var(sv, ename, tag):
        return type(sv) is StvVariant and sv.enum_name == ename and sv.tag == tag

    def _infer_ty(self, expr, env):
        k = expr[0]
        if k == "int":
            return expr[2]
        if k == "cast":
            return expr[3]
        if k == "var":
            n = expr[1]
            if n in env:
                return env[n]
            return self.const_tys.get(n)
        if k == "index":
            ct = self._infer_ty(expr[1], env)
            if ct:
                ct = re.sub(r"^&(?:mut\s*)?", "", ct)
                m = re.match(r"\[([a-z0-9]+)", ct)
                if m:
                    return m.group(1)
            return None
        if k == "un":
            if expr[1] in ("~", "-"):
                return self._infer_ty(expr[2], env)
            return None
        if k == "bin":
            return self._infer_ty(expr[2], env)
        if k == "call" and expr[1][0] == "var":
            return self.fn_ret_tys.get(expr[1][1])
        return None

    def _wrap_ty(self, code, ty):
        if ty == "u8":
            return f"(({code}) & 255)"
        if ty == "u16":
            return f"(({code}) & 65535)"
        if ty == "u32":
            return f"(({code}) & 4294967295)"
        if ty == "u64":
            return f"(({code}) & 18446744073709551615)"
        if ty == "usize":
            return f"usize({code})"
        if ty in ("i32", "i64"):
            return f"{ty}({code})"
        return code

    def _safe_name(self, name):
        if name in ("def", "class", "import", "from", "pass", "in", "is", "lambda", "global", "nonlocal", "with", "as", "assert", "del", "elif", "except", "finally", "raise", "try", "yield", "and", "or", "not"):
            return "_stv_" + name
        return name

    def _emit_fn(self, fname, params, body):
        env = {}
        pnames = []
        for pn, pt in params:
            sn = self._safe_name(pn)
            pnames.append(sn)
            env[pn] = pt
        out = [f"def {fname}({', '.join(pnames)}):"]
        self._tmp_id = 0
        self._emit_block(body, env, out, 1)
        if len(out) == 1:
            out.append("    pass")
        return out

    def _tmp(self):
        self._tmp_id += 1
        return f"_t{self._tmp_id}"

    def _emit_block(self, stmts, env, out, ind):
        pad = "    " * ind
        if not stmts:
            out.append(pad + "pass")
            return
        for st in stmts:
            k = st[0]
            if k == "let":
                _, name, ty, expr, _is_mut = st
                sn = self._safe_name(name)
                inferred = ty if ty else self._infer_ty(expr, env)
                rhs = self._emit_expr(expr, env)
                if inferred in ("u8", "u16", "u32", "u64", "usize", "i32", "i64"):
                    rhs = self._wrap_ty(rhs, inferred)
                else:
                    rhs = f"clone_val({rhs})"
                out.append(f"{pad}{sn} = {rhs}")
                if inferred:
                    env[name] = inferred
            elif k == "let_else":
                _, pat_enum, pat_var, bind, expr, else_blk = st
                t = self._tmp()
                out.append(f"{pad}{t} = {self._emit_expr(expr, env)}")
                out.append(f"{pad}if __match_var({t}, {pat_enum!r}, {pat_var!r}):")
                if bind != "_":
                    out.append(f"{pad}    {self._safe_name(bind)} = clone_val({t}.value)")
                else:
                    out.append(f"{pad}    pass")
                out.append(f"{pad}else:")
                self._emit_block(else_blk, dict(env), out, ind + 1)
            elif k == "assign":
                _, lhs, rhs = st
                rval = self._emit_expr(rhs, env)
                lk = lhs[0]
                if lk == "var":
                    sn = self._safe_name(lhs[1])
                    t = env.get(lhs[1])
                    if t in ("u8", "u16", "u32", "u64", "usize", "i32", "i64"):
                        out.append(f"{pad}{sn} = {self._wrap_ty(rval, t)}")
                    else:
                        out.append(f"{pad}{sn} = clone_val({rval})")
                elif lk == "deref":
                    out.append(f"{pad}__set_ref({self._emit_expr(lhs[1], env)}, {rval})")
                elif lk == "index":
                    out.append(f"{pad}__set_idx({self._emit_expr(lhs[1], env)}, {self._emit_expr(lhs[2], env)}, {rval})")
                elif lk == "field":
                    out.append(f"{pad}__set_fld({self._emit_expr(lhs[1], env)}, {lhs[2]!r}, {rval})")
            elif k == "return":
                _, expr = st
                if expr is None:
                    out.append(f"{pad}return None")
                else:
                    out.append(f"{pad}return clone_val({self._emit_expr(expr, env)})")
            elif k == "while":
                _, cond, body = st
                out.append(f"{pad}while {self._emit_expr(cond, env)}:")
                self._emit_block(body, env, out, ind + 1)
            elif k == "if":
                _, cond, tblk, eblk = st
                out.append(f"{pad}if {self._emit_expr(cond, env)}:")
                self._emit_block(tblk, dict(env), out, ind + 1)
                if eblk:
                    out.append(f"{pad}else:")
                    self._emit_block(eblk, dict(env), out, ind + 1)
            elif k == "match":
                _, scrut, arms = st
                t = self._tmp()
                out.append(f"{pad}{t} = {self._emit_expr(scrut, env)}")
                first = True
                for pat, abody in arms:
                    kw = "if" if first else "elif"
                    first = False
                    pk = pat[0]
                    if pk == "wild":
                        out.append(f"{pad}else:")
                        self._emit_block(abody, dict(env), out, ind + 1)
                        break
                    if pk == "variant":
                        _, ename, tag, bind = pat
                        out.append(f"{pad}{kw} __match_var({t}, {ename!r}, {tag!r}):")
                        if bind is not None and bind != "_":
                            out.append(f"{pad}    {self._safe_name(bind)} = clone_val({t}.value)")
                        self._emit_block(abody, dict(env), out, ind + 1)
                    elif pk == "ident":
                        out.append(f"{pad}else:")
                        out.append(f"{pad}    {self._safe_name(pat[1])} = clone_val({t})")
                        self._emit_block(abody, dict(env), out, ind + 1)
                        break
            elif k == "block":
                self._emit_block(st[1], dict(env), out, ind)
            elif k == "expr":
                out.append(f"{pad}{self._emit_expr(st[1], env)}")

    def _emit_ref(self, expr, env):
        k = expr[0]
        if k == "var":
            return self._safe_name(expr[1])
        if k == "deref":
            return self._emit_expr(expr[1], env)
        if k == "index":
            return f"__mkref_idx(lambda: {self._emit_expr(expr[1], env)}, {self._emit_expr(expr[2], env)})"
        if k == "field":
            return f"__mkref_fld(lambda: {self._emit_expr(expr[1], env)}, {expr[2]!r})"
        if k == "slice":
            return f"StvMutSlice({self._emit_expr(expr[1], env)}, {self._emit_expr(expr[2], env)}, {self._emit_expr(expr[3], env)})"
        return self._emit_expr(expr, env)

    def _emit_expr(self, expr, env):
        k = expr[0]
        if k == "int":
            val, suf = expr[1], expr[2]
            return str(cast_val(val, suf) if suf else val)
        if k == "bool":
            return "True" if expr[1] else "False"
        if k == "unit":
            return "None"
        if k == "var":
            return self._safe_name(expr[1])
        if k == "arr":
            return "[" + ", ".join(self._emit_expr(x, env) for x in expr[1]) + "]"
        if k == "arr_rep":
            elem_code = self._emit_expr(expr[1], env)
            cnt_code = self._emit_expr(expr[2], env)
            if expr[1][0] in ("int", "bool"):
                return f"([{elem_code}] * ({cnt_code}))"
            return f"[clone_val({elem_code}) for _ in range({cnt_code})]"
        if k == "struct":
            _, _sn, flds = expr
            inner = ", ".join(f"{fn!r}: clone_val({self._emit_expr(fe, env)})" for fn, fe in flds)
            return "StvStruct({" + inner + "})"
        if k == "ref":
            return self._emit_ref(expr[2], env)
        if k == "deref":
            return f"__get_ref({self._emit_expr(expr[1], env)})"
        if k == "index":
            return f"__res({self._emit_expr(expr[1], env)})[{self._emit_expr(expr[2], env)}]"
        if k == "slice":
            return f"__res({self._emit_expr(expr[1], env)})[{self._emit_expr(expr[2], env)}:{self._emit_expr(expr[3], env)}]"
        if k == "field":
            obj_e, fld = expr[1], expr[2]
            if obj_e[0] == "var" and obj_e[1] in self.enums:
                if fld == "None":
                    return f"getattr({obj_e[1]}, 'None')"
                return f"{obj_e[1]}.{fld}"
            if obj_e[0] == "var" and obj_e[1] == "barriers":
                return f"barriers.{fld}"
            if obj_e[0] == "var" and obj_e[1] in self.imported_mods:
                return f"{obj_e[1]}.{fld}"
            return f"__res({self._emit_expr(obj_e, env)})[{fld!r}]"
        if k == "size_of":
            ty = expr[1]
            if ty in ("u8", "i8", "bool"):
                return "1"
            if ty in ("u16", "i16"):
                return "2"
            if ty in ("u32", "i32"):
                return "4"
            if ty in ("u64", "i64", "usize", "isize"):
                return "8"
            return "64"
        if k == "cast":
            _, _op, inner, ty = expr
            if ty.startswith("*"):
                if inner[0] == "ref":
                    sub = inner[2]
                    if sub[0] == "index":
                        return f"stv_mk_ptr(__res({self._emit_expr(sub[1], env)}), {self._emit_expr(sub[2], env)}, {ty!r})"
                    return f"stv_mk_ptr(__res({self._emit_expr(sub, env)}), None, {ty!r})"
                return f"stv_mk_ptr({self._emit_expr(inner, env)}, None, {ty!r})"
            return self._wrap_ty(self._emit_expr(inner, env), ty)
        if k == "un":
            _, op, inner = expr
            ie = self._emit_expr(inner, env)
            if op == "!":
                return f"(not ({ie}))"
            if op == "~":
                return self._wrap_ty(f"(~({ie}))", self._infer_ty(inner, env))
            return f"(-({ie}))"
        if k == "if_expr":
            _, c, te, ee = expr
            return f"(({self._emit_expr(te, env)}) if ({self._emit_expr(c, env)}) else ({self._emit_expr(ee, env)}))"
        if k == "bin":
            _, op, le, re_ = expr
            if op == "&&":
                return f"(bool({self._emit_expr(le, env)}) and bool({self._emit_expr(re_, env)}))"
            if op == "||":
                return f"(bool({self._emit_expr(le, env)}) or bool({self._emit_expr(re_, env)}))"
            a = self._emit_expr(le, env)
            b_ = self._emit_expr(re_, env)
            if op in ("==", "!=", "<", "<=", ">", ">="):
                return f"(({a}) {op} ({b_}))"
            if op == "/":
                return f"stv_div({a}, {b_})"
            if op == "%":
                return f"stv_mod({a}, {b_})"
            py_op = {"+": "+", "+%": "+", "-": "-", "-%": "-", "*": "*", "*%": "*", "&": "&", "|": "|", "^": "^", "<<": "<<", ">>": ">>"}[op]
            res = f"(({a}) {py_op} ({b_}))"
            ty = self._infer_ty(le, env)
            if op in ("+%", "-%", "*%", "<<") and ty in ("u8", "u16", "u32", "u64", "usize", "i32", "i64"):
                return self._wrap_ty(res, ty)
            return res
        if k == "call":
            _, callee, arg_exprs = expr
            if callee[0] == "field" and callee[2] == "len":
                return f"len(__res({self._emit_expr(callee[1], env)}))"
            if callee[0] == "field" and callee[1][0] == "var" and callee[1][1] == "barriers":
                return "None"
            if callee[0] == "field" and callee[1][0] == "var" and callee[1][1] == "hw_state":
                args = ", ".join(self._emit_expr(ae, env) for ae in arg_exprs)
                return f"hw_state.{callee[2]}({args})"
            if callee[0] == "field" and callee[1][0] == "var" and callee[1][1] in self.imported_mods:
                args = ", ".join(self._emit_expr(ae, env) for ae in arg_exprs)
                return f"{callee[1][1]}.{callee[2]}({args})"
            if callee[0] == "field" and callee[1][0] == "var" and callee[1][1] in self.enums:
                args = ", ".join(self._emit_expr(ae, env) for ae in arg_exprs)
                return f"{callee[1][1]}.{callee[2]}({args})"
            if callee[0] == "var":
                args = ", ".join(self._emit_expr(ae, env) for ae in arg_exprs)
                return f"{callee[1]}({args})"
        raise RuntimeError(f"Unsupported expr {expr!r}")


def read_text(path):
    with open(path, "r", encoding="utf-8") as fh:
        return fh.read()


def make_interpreter(src, imports=None):
    return CompiledStvModule(src, imports=imports)


def check_no_comments_and_lint():
    r = subprocess.run(
        [sys.executable, os.path.join(REPO_ROOT, "tools", "lint_stave.py"), "security"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, f"lint_stave failed:\n{r.stdout}\n{r.stderr}"
    for p in (KEYSTORE_STV, TLS13_STV, LOCAL_STV, VBA_STV, os.path.abspath(__file__)):
        txt = read_text(p)
        for lineno, line in enumerate(txt.splitlines(), 1):
            assert SLASH2 not in line, f"line comment in {p}:{lineno}"
            assert BOPEN not in line and BCLOSE not in line, f"block comment in {p}:{lineno}"
            assert HASH_CH not in line, f"hash comment in {p}:{lineno}"
            assert DASHDASH not in line, f"dash-dash in {p}:{lineno}"
            assert LOPEN not in line, f"lean comment in {p}:{lineno}"


def check_no_forbidden_classical_tokens():
    for p in (KEYSTORE_STV, TLS13_STV, LOCAL_STV, VBA_STV):
        txt = read_text(p)
        for tok in FORBIDDEN_CLASSICAL_TOKENS:
            assert tok not in txt, f"Forbidden classical crypto token {tok!r} found in {p}"


def extract_lean_nat_consts(text):
    out = {}
    for m in re.finditer(r"\bdef\s+([A-Za-z0-9_]+)\s*:\s*(?:Nat|UInt(?:8|16|32|64)|Int)\s*:=\s*(0x[0-9a-fA-F_]+|[0-9]+)", text):
        raw = m.group(2).replace("_", "")
        out[m.group(1)] = int(raw, 16) if raw.startswith("0x") else int(raw, 10)
    return out


def check_lean_parity(ks, tls, loc):
    lean_files = sorted(f for f in os.listdir(LEAN_DIR) if f.endswith(".lean"))
    assert len(lean_files) == 8, f"Expected 8 Lean modules in {LEAN_DIR}, got {len(lean_files)}: {lean_files}"
    lean_consts = {}
    for lf in lean_files:
        txt = read_text(os.path.join(LEAN_DIR, lf))
        lean_consts.update(extract_lean_nat_consts(txt))
    vba_txt = read_text(VBA_STV)
    vba_digest_m = re.search(r"const\s+VERITY_DIGEST_BYTES\s*:\s*usize\s*=\s*(\d+)usize\s*;", vba_txt)
    assert vba_digest_m, "VERITY_DIGEST_BYTES missing in verified_boot_auth"
    vba_digest_bytes = int(vba_digest_m.group(1), 10)
    pairs = [
        ("keyAlgCnsa2Aes256Gcm", ks.consts["KEY_ALG_CNSA2_AES_256_GCM"]),
        ("keyAlgCnsa2MlDsa87", ks.consts["KEY_ALG_CNSA2_ML_DSA_87"]),
        ("tlsCipherAes256GcmSha384", tls.consts["TLS_CIPHER_AES_256_GCM_SHA384"]),
        ("tlsGroupMlKem1024", tls.consts["TLS_GROUP_ML_KEM_1024"]),
        ("tlsSigMlDsa87", tls.consts["TLS_SIG_ML_DSA_87"]),
        ("mlKemQ", tls.consts["ML_KEM_1024_Q"]),
        ("mlKemK", tls.consts["ML_KEM_1024_K"]),
        ("mlKemInv128", tls.consts["ML_KEM_INV_128"]),
        ("mlKemZeta", 17),
        ("cnsa2PkgSchemeMlDsa87Id", loc.consts["CNSA2_ML_DSA_87_SCHEME_ID"]),
        ("mlDsaQ", loc.consts["ML_DSA_87_Q"]),
        ("mlDsaK", loc.consts["ML_DSA_87_K"]),
        ("mlDsaL", loc.consts["ML_DSA_87_L"]),
        ("mlDsaOmega", loc.consts["ML_DSA_87_OMEGA"]),
        ("mlDsaZeta", 1753),
        ("mlDsaInv256", loc.consts["ML_DSA_INV_256"]),
        ("mlDsaGamma1", loc.consts["ML_DSA_87_GAMMA1"]),
        ("mlDsaGamma2", loc.consts["ML_DSA_87_GAMMA2"]),
        ("mlDsaBeta", loc.consts["ML_DSA_87_BETA"]),
        ("lmsDigestBytes", vba_digest_bytes),
    ]
    for name, stv_val in pairs:
        assert name in lean_consts, f"Lean constant missing across 7 BraceSec modules: {name}"
        assert lean_consts[name] == stv_val, f"Lean parity mismatch for {name}: lean={lean_consts[name]} stv={stv_val}"
    assert lean_consts["mlDsaGamma1"] - lean_consts["mlDsaBeta"] == loc.consts["ML_DSA_87_Z_BOUND"], "mlDsaZBound mismatch"


def check_constant_time_discipline():
    ks_src = read_text(KEYSTORE_STV)
    tls_src = read_text(TLS13_STV)
    loc_src = read_text(LOCAL_STV)
    ghash_m = re.search(r"fn ghash_mul\b.*?\n\}", ks_src, re.S)
    assert ghash_m, "ghash_mul missing"
    ghash_body = ghash_m.group(0)
    assert "if " not in ghash_body, "ghash_mul must be branchless"
    assert "hw_state.scrub_raw_range_checked" in ghash_body, "ghash_mul must scrub v"
    for zfn in ("zeroize_slice", "zeroize_arr16", "zeroize_arr32", "zeroize_rk"):
        zm = re.search(rf"fn {zfn}\b.*?\n\}}", ks_src, re.S)
        assert zm and "hw_state.scrub_raw_range_checked" in zm.group(0), f"{zfn} must use hw_state.scrub_raw_range_checked"
    for wfn in ("revoke_key_slot", "emergency_wipe_vault"):
        wm = re.search(rf"pub fn {wfn}\b.*?\n\}}", ks_src, re.S)
        assert wm, f"{wfn} missing"
        assert "hw_state.scrub_raw_range_checked" in wm.group(0), f"{wfn} must scrub via hw_state"
        assert "barriers.dc_civac_ref" in wm.group(0) and "barriers.dsb_ish()" in wm.group(0), f"{wfn} must issue dc_civac_ref + dsb_ish"
    open_m = re.search(r"pub fn aes256_gcm_open_detached\b.*?\n\}", ks_src, re.S)
    assert open_m, "aes256_gcm_open_detached missing"
    open_body = open_m.group(0)
    pos_eq = open_body.find("ct_tag_eq_16")
    pos_dec = open_body.find("gcm_gctr")
    assert pos_eq != -1 and pos_dec != -1 and pos_eq < pos_dec, "tag verify must precede decrypt"
    assert "if pt_out.len() != ct.len() {\n        zeroize_slice(pt_out);" in open_body, "pt_out must be zeroized on length mismatch"
    assert "zeroize_slice(pt_out)" in open_body and "barriers.compiler_fence()" in open_body
    assert "zeroize_arr16(&mut expected_tag)" in open_body, "expected_tag must be zeroized"
    dec_m = re.search(r"pub fn ml_kem_1024_decaps\b.*?\n\}", tls_src, re.S)
    assert dec_m, "ml_kem_1024_decaps missing"
    assert "eq_mask" in dec_m.group(0) and "neq_mask" in dec_m.group(0), "FO implicit rejection must be masked"
    assert "barriers.compiler_fence()" in dec_m.group(0), "FO implicit rejection must include compiler_fence"
    for zvar in ("&mut ek", "&mut z", "&mut m_prime", "&mut kr_prime", "&mut k_prime", "&mut r_prime", "&mut k_bar", "&mut ct_prime"):
        assert zvar in dec_m.group(0), f"ml_kem_1024_decaps must zeroize {zvar}"
    kem_mod_m = re.search(r"fn kem_mod_q\b.*?\n\}", tls_src, re.S)
    assert kem_mod_m and " % " not in kem_mod_m.group(0) and "if " not in kem_mod_m.group(0), "kem_mod_q must be branchless Barrett"
    kem_ct_m = re.search(r"fn kem_ct_eq_32\b.*?\n\}", tls_src, re.S)
    assert kem_ct_m and "barriers.compiler_fence()" in kem_ct_m.group(0), "kem_ct_eq_32 must include compiler_fence"
    ver_m = re.search(r"fn ml_dsa_87_verify_core\b.*?\n\}", loc_src, re.S)
    assert ver_m, "ml_dsa_87_verify_core missing"
    assert "ct_digest_eq_64" in ver_m.group(0), "c_tilde check must use ct_digest_eq_64"
    ct48_m = re.search(r"pub fn ct_digest_eq_48\b.*?\n\}", loc_src, re.S)
    ct64_m = re.search(r"pub fn ct_digest_eq_64\b.*?\n\}", loc_src, re.S)
    assert ct48_m and "barriers.compiler_fence()" in ct48_m.group(0), "ct_digest_eq_48 must include compiler_fence"
    assert ct64_m and "barriers.compiler_fence()" in ct64_m.group(0), "ct_digest_eq_64 must include compiler_fence"


def ref_aes256_gcm_seal(key, nonce, aad, pt):
    def gf_mul(a, b):
        p = 0
        for _ in range(8):
            if b & 1:
                p ^= a
            hi = a & 0x80
            a = (a << 1) & 0xFF
            if hi:
                a ^= 0x1B
            b >>= 1
        return p

    def gf_inv(a):
        r = a
        for _ in range(6):
            r = gf_mul(r, r)
            r = gf_mul(r, a)
        return gf_mul(r, r)

    def rotl8(x, n):
        return ((x << n) | (x >> (8 - n))) & 0xFF

    sbox = []
    for x in range(256):
        y = gf_inv(x)
        sbox.append(y ^ rotl8(y, 1) ^ rotl8(y, 2) ^ rotl8(y, 3) ^ rotl8(y, 4) ^ 0x63)

    rcon = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40]

    def sub_word(w):
        return (
            (sbox[(w >> 24) & 0xFF] << 24)
            | (sbox[(w >> 16) & 0xFF] << 16)
            | (sbox[(w >> 8) & 0xFF] << 8)
            | sbox[w & 0xFF]
        )

    w = [int.from_bytes(key[4 * i:4 * i + 4], "big") for i in range(8)]
    for i in range(8, 60):
        t = w[i - 1]
        if i % 8 == 0:
            t = sub_word(((t << 8) | (t >> 24)) & 0xFFFFFFFF) ^ (rcon[divmod(i, 8)[0] - 1] << 24)
        elif i % 8 == 4:
            t = sub_word(t)
        w.append(w[i - 8] ^ t)

    def aes_enc(blk):
        s = list(blk)
        for c in range(4):
            wd = w[c]
            for r in range(4):
                s[4 * c + r] ^= (wd >> (24 - 8 * r)) & 0xFF
        for rnd in range(1, 15):
            s = [sbox[b] for b in s]
            s = [
                s[0], s[5], s[10], s[15],
                s[4], s[9], s[14], s[3],
                s[8], s[13], s[2], s[7],
                s[12], s[1], s[6], s[11],
            ]
            if rnd < 14:
                ns = [0] * 16
                for c in range(4):
                    a0, a1, a2, a3 = s[4 * c:4 * c + 4]
                    ns[4 * c] = gf_mul(a0, 2) ^ gf_mul(a1, 3) ^ a2 ^ a3
                    ns[4 * c + 1] = a0 ^ gf_mul(a1, 2) ^ gf_mul(a2, 3) ^ a3
                    ns[4 * c + 2] = a0 ^ a1 ^ gf_mul(a2, 2) ^ gf_mul(a3, 3)
                    ns[4 * c + 3] = gf_mul(a0, 3) ^ a1 ^ a2 ^ gf_mul(a3, 2)
                s = ns
            for c in range(4):
                wd = w[4 * rnd + c]
                for r in range(4):
                    s[4 * c + r] ^= (wd >> (24 - 8 * r)) & 0xFF
        return bytes(s)

    def gmul(x, y):
        z = 0
        v = y
        r = 0xE1 << 120
        for i in range(128):
            if (x >> (127 - i)) & 1:
                z ^= v
            if v & 1:
                v = (v >> 1) ^ r
            else:
                v >>= 1
        return z

    h = int.from_bytes(aes_enc(b"\x00" * 16), "big")
    j0 = nonce + b"\x00\x00\x00\x01"
    ct = bytearray()
    ctr = int.from_bytes(j0[12:], "big")
    for off in range(0, len(pt), 16):
        ctr = (ctr + 1) & 0xFFFFFFFF
        ks = aes_enc(j0[:12] + ctr.to_bytes(4, "big"))
        chunk = pt[off:off + 16]
        ct.extend(a ^ b for a, b in zip(chunk, ks))
    acc = 0
    for data in (aad, bytes(ct)):
        for off in range(0, len(data), 16):
            blk = data[off:off + 16].ljust(16, b"\x00")
            acc = gmul(acc ^ int.from_bytes(blk, "big"), h)
    lens = (len(aad) * 8).to_bytes(8, "big") + (len(ct) * 8).to_bytes(8, "big")
    acc = gmul(acc ^ int.from_bytes(lens, "big"), h)
    tag = bytes(a ^ b for a, b in zip(acc.to_bytes(16, "big"), aes_enc(j0)))
    return bytes(ct), tag


KEM_Q = 3329
KEM_K = 4


def kem_bitrev(x, bits):
    r = 0
    for _ in range(bits):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


KEM_ZETAS = [pow(17, kem_bitrev(i, 7), KEM_Q) for i in range(128)]


def py_kem_sample_ntt(rho, b0, b1):
    st = hashlib.shake_128(rho + bytes([b0, b1])).digest(840)
    out = []
    i = 0
    while len(out) < 256:
        d1 = st[i] | ((st[i + 1] & 0x0F) << 8)
        d2 = (st[i + 1] >> 4) | (st[i + 2] << 4)
        i += 3
        if d1 < KEM_Q:
            out.append(d1)
        if d2 < KEM_Q and len(out) < 256:
            out.append(d2)
    return out


def py_kem_cbd2(buf):
    out = []
    for i in range(256):
        nib = (buf[i >> 1] & 0x0F) if (i & 1) == 0 else ((buf[i >> 1] >> 4) & 0x0F)
        a = (nib & 1) + ((nib >> 1) & 1)
        b = ((nib >> 2) & 1) + ((nib >> 3) & 1)
        out.append((a - b) % KEM_Q)
    return out


def py_kem_ntt(f):
    f = list(f)
    k = 1
    length = 128
    while length >= 2:
        start = 0
        while start < 256:
            z = KEM_ZETAS[k]
            k += 1
            for j in range(start, start + length):
                t = (z * f[j + length]) % KEM_Q
                f[j + length] = (f[j] - t) % KEM_Q
                f[j] = (f[j] + t) % KEM_Q
            start += 2 * length
        length >>= 1
    return f


def py_kem_inv_ntt(f):
    f = list(f)
    k = 127
    length = 2
    while length <= 128:
        start = 0
        while start < 256:
            z = KEM_ZETAS[k]
            k -= 1
            for j in range(start, start + length):
                t = f[j]
                f[j] = (t + f[j + length]) % KEM_Q
                f[j + length] = (z * (f[j + length] - t)) % KEM_Q
            start += 2 * length
        length <<= 1
    inv128 = pow(128, -1, KEM_Q)
    return [(x * inv128) % KEM_Q for x in f]


def py_kem_mul_ntts(f, g):
    out = [0] * 256
    for i in range(128):
        z = KEM_ZETAS[64 + (i >> 1)]
        gamma = z if (i & 1) == 0 else (KEM_Q - z)
        a0, a1 = f[2 * i], f[2 * i + 1]
        b0, b1 = g[2 * i], g[2 * i + 1]
        out[2 * i] = (a0 * b0 + a1 * b1 * gamma) % KEM_Q
        out[2 * i + 1] = (a0 * b1 + a1 * b0) % KEM_Q
    return out


def py_kem_encode(f, d):
    acc = 0
    bits = 0
    out = bytearray()
    mask = (1 << d) - 1
    for v in f:
        acc |= (v & mask) << bits
        bits += d
        while bits >= 8:
            out.append(acc & 0xFF)
            acc >>= 8
            bits -= 8
    return bytes(out)


def py_kem_decode(data, d):
    acc = 0
    bits = 0
    pos = 0
    out = []
    mask = (1 << d) - 1
    for _ in range(256):
        while bits < d:
            acc |= data[pos] << bits
            pos += 1
            bits += 8
        out.append(acc & mask)
        acc >>= d
        bits -= d
    return out


def py_kem_compress(x, d):
    return divmod(((x % KEM_Q) << d) + 1664, KEM_Q)[0] & ((1 << d) - 1)


def py_kem_decompress(y, d):
    return ((y * KEM_Q) + (1 << (d - 1))) >> d


def py_ml_kem_1024_keygen(d, z):
    g = hashlib.sha3_512(d + bytes([KEM_K])).digest()
    rho, sigma = g[:32], g[32:]
    s_hat = []
    e_hat = []
    n = 0
    for _ in range(KEM_K):
        s_hat.append(py_kem_ntt(py_kem_cbd2(hashlib.shake_256(sigma + bytes([n])).digest(128))))
        n += 1
    for _ in range(KEM_K):
        e_hat.append(py_kem_ntt(py_kem_cbd2(hashlib.shake_256(sigma + bytes([n])).digest(128))))
        n += 1
    t_hat = []
    for i in range(KEM_K):
        acc = list(e_hat[i])
        for j in range(KEM_K):
            a_ij = py_kem_sample_ntt(rho, j, i)
            prod = py_kem_mul_ntts(a_ij, s_hat[j])
            acc = [(acc[c] + prod[c]) % KEM_Q for c in range(256)]
        t_hat.append(acc)
    ek = b"".join(py_kem_encode(p, 12) for p in t_hat) + rho
    dk_pke = b"".join(py_kem_encode(p, 12) for p in s_hat)
    dk = dk_pke + ek + hashlib.sha3_256(ek).digest() + z
    return ek, dk


def py_ml_kem_1024_encaps(ek, m):
    h_ek = hashlib.sha3_256(ek).digest()
    kr = hashlib.sha3_512(m + h_ek).digest()
    ss, r = kr[:32], kr[32:]
    t_hat = [py_kem_decode(ek[i * 384:(i + 1) * 384], 12) for i in range(KEM_K)]
    rho = ek[1536:]
    y_hat = []
    n = 0
    for _ in range(KEM_K):
        y_hat.append(py_kem_ntt(py_kem_cbd2(hashlib.shake_256(r + bytes([n])).digest(128))))
        n += 1
    u_parts = []
    for i in range(KEM_K):
        acc = [0] * 256
        for j in range(KEM_K):
            a_ji = py_kem_sample_ntt(rho, i, j)
            prod = py_kem_mul_ntts(a_ji, y_hat[j])
            acc = [(acc[c] + prod[c]) % KEM_Q for c in range(256)]
        e1 = py_kem_cbd2(hashlib.shake_256(r + bytes([n])).digest(128))
        n += 1
        u_poly = [py_kem_compress((x + e) % KEM_Q, 11) for x, e in zip(py_kem_inv_ntt(acc), e1)]
        u_parts.append(py_kem_encode(u_poly, 11))
    v_acc = [0] * 256
    for i in range(KEM_K):
        prod = py_kem_mul_ntts(t_hat[i], y_hat[i])
        v_acc = [(v_acc[c] + prod[c]) % KEM_Q for c in range(256)]
    e2 = py_kem_cbd2(hashlib.shake_256(r + bytes([n])).digest(128))
    mu = [py_kem_decompress(b, 1) for b in py_kem_decode(m, 1)]
    v_poly = [py_kem_compress((x + e + mv) % KEM_Q, 5) for x, e, mv in zip(py_kem_inv_ntt(v_acc), e2, mu)]
    ct = b"".join(u_parts) + py_kem_encode(v_poly, 5)
    return ct, ss


DSA_Q = 8380417
DSA_K = 8
DSA_L = 7
DSA_TAU = 60
DSA_GAMMA1 = 524288
DSA_GAMMA2 = 261888
DSA_BETA = 120
DSA_OMEGA = 75
DSA_ZETAS = [pow(1753, kem_bitrev(i, 8), DSA_Q) for i in range(256)]


def py_dsa_ntt(w):
    w = list(w)
    m = 0
    length = 128
    while length >= 1:
        start = 0
        while start < 256:
            m += 1
            z = DSA_ZETAS[m]
            for j in range(start, start + length):
                t = (z * w[j + length]) % DSA_Q
                w[j + length] = (w[j] - t) % DSA_Q
                w[j] = (w[j] + t) % DSA_Q
            start += 2 * length
        length >>= 1
    return w


def py_dsa_inv_ntt(w):
    w = list(w)
    m = 256
    length = 1
    while length <= 128:
        start = 0
        while start < 256:
            m -= 1
            z = -DSA_ZETAS[m] % DSA_Q
            for j in range(start, start + length):
                t = w[j]
                w[j] = (t + w[j + length]) % DSA_Q
                w[j + length] = (z * (t - w[j + length])) % DSA_Q
            start += 2 * length
        length <<= 1
    inv256 = pow(256, -1, DSA_Q)
    return [(x * inv256) % DSA_Q for x in w]


def py_dsa_expand_a(rho):
    A = []
    for i in range(DSA_K):
        row = []
        for j in range(DSA_L):
            raw = hashlib.shake_128(rho + bytes([j, i])).digest(1024)
            poly = []
            pos = 0
            while len(poly) < 256:
                c = raw[pos] | (raw[pos + 1] << 8) | ((raw[pos + 2] & 0x7F) << 16)
                pos += 3
                if c < DSA_Q:
                    poly.append(c)
            row.append(poly)
        A.append(row)
    return A


def py_dsa_expand_s(rho_p):
    def sample_eta2(nonce):
        raw = hashlib.shake_256(rho_p + nonce.to_bytes(2, "little")).digest(400)
        out = []
        pos = 0
        while len(out) < 256:
            b = raw[pos]
            pos += 1
            z0 = b & 0x0F
            z1 = b >> 4
            if z0 < 15:
                out.append((2 - (z0 % 5)) % DSA_Q)
            if z1 < 15 and len(out) < 256:
                out.append((2 - (z1 % 5)) % DSA_Q)
        return out

    s1 = [sample_eta2(r) for r in range(DSA_L)]
    s2 = [sample_eta2(DSA_L + r) for r in range(DSA_K)]
    return s1, s2


def py_dsa_power2round(r):
    r = r % DSA_Q
    t = r & 0x1FFF
    r0 = t - 8192 if t > 4096 else t
    r1 = (r - r0) >> 13
    return r1, r0


def py_dsa_decompose(r):
    r = r % DSA_Q
    step = 2 * DSA_GAMMA2
    t = r % step
    r0 = t - step if t > DSA_GAMMA2 else t
    if r - r0 == DSA_Q - 1:
        return 0, r0 - 1
    return divmod(r - r0, step)[0], r0


def py_dsa_center(x):
    x = x % DSA_Q
    return x - DSA_Q if x > (DSA_Q >> 1) else x


def py_dsa_make_hint(z, r):
    r1, _ = py_dsa_decompose(r)
    v1, _ = py_dsa_decompose(r + z)
    return 1 if r1 != v1 else 0


def py_dsa_sample_in_ball(c_tilde):
    raw = hashlib.shake_256(c_tilde).digest(512)
    signs = int.from_bytes(raw[:8], "little")
    pos = 8
    c = [0] * 256
    for i in range(256 - DSA_TAU, 256):
        while True:
            j = raw[pos]
            pos += 1
            if j <= i:
                break
        c[i] = c[j]
        c[j] = 1 if (signs & 1) == 0 else (DSA_Q - 1)
        signs >>= 1
    return c


def py_dsa_pack_t1(t1_vec):
    out = bytearray()
    for p in t1_vec:
        for i in range(0, 256, 4):
            a, b, c, d = p[i], p[i + 1], p[i + 2], p[i + 3]
            out.append(a & 0xFF)
            out.append(((a >> 8) | (b << 2)) & 0xFF)
            out.append(((b >> 6) | (c << 4)) & 0xFF)
            out.append(((c >> 4) | (d << 6)) & 0xFF)
            out.append((d >> 2) & 0xFF)
    return bytes(out)


def py_dsa_pack_z(z_vec):
    out = bytearray()
    for p in z_vec:
        for i in range(0, 256, 2):
            v0 = DSA_GAMMA1 - py_dsa_center(p[i])
            v1 = DSA_GAMMA1 - py_dsa_center(p[i + 1])
            out.append(v0 & 0xFF)
            out.append((v0 >> 8) & 0xFF)
            out.append(((v0 >> 16) | (v1 << 4)) & 0xFF)
            out.append((v1 >> 4) & 0xFF)
            out.append((v1 >> 12) & 0xFF)
    return bytes(out)


def py_dsa_pack_h(h_vec):
    y = bytearray(DSA_OMEGA + DSA_K)
    idx = 0
    for i in range(DSA_K):
        for j in range(256):
            if h_vec[i][j] == 1:
                y[idx] = j
                idx += 1
        y[DSA_OMEGA + i] = idx
    return bytes(y)


def py_dsa_w1_encode(w1_vec):
    out = bytearray()
    for p in w1_vec:
        for i in range(0, 256, 2):
            out.append((p[i] & 0x0F) | ((p[i + 1] & 0x0F) << 4))
    return bytes(out)


def py_ml_dsa_87_keygen_sign(seed, msg):
    exp = hashlib.shake_256(seed + bytes([DSA_K, DSA_L])).digest(128)
    rho, rho_p, key_k = exp[:32], exp[32:96], exp[96:128]
    A = py_dsa_expand_a(rho)
    s1, s2 = py_dsa_expand_s(rho_p)
    s1_hat = [py_dsa_ntt(p) for p in s1]
    s2_hat = [py_dsa_ntt(p) for p in s2]
    t = []
    for i in range(DSA_K):
        acc = [0] * 256
        for j in range(DSA_L):
            acc = [(acc[c] + A[i][j][c] * s1_hat[j][c]) % DSA_Q for c in range(256)]
        t_i = [(x + s2[i][c]) % DSA_Q for c, x in enumerate(py_dsa_inv_ntt(acc))]
        t.append(t_i)
    t1 = []
    t0 = []
    for p in t:
        p1, p0 = [], []
        for x in p:
            a, b = py_dsa_power2round(x)
            p1.append(a)
            p0.append(b % DSA_Q)
        t1.append(p1)
        t0.append(p0)
    pk = rho + py_dsa_pack_t1(t1)
    tr = hashlib.shake_256(pk).digest(64)
    mu = hashlib.shake_256(tr + b"\x00\x00" + msg).digest(64)
    rho_pp = hashlib.shake_256(key_k + (b"\x00" * 32) + mu).digest(64)
    t0_hat = [py_dsa_ntt(p) for p in t0]
    kappa = 0
    while True:
        y = []
        for r in range(DSA_L):
            raw = hashlib.shake_256(rho_pp + (kappa + r).to_bytes(2, "little")).digest(640)
            p = []
            for i in range(0, 640, 5):
                v0 = (raw[i] | (raw[i + 1] << 8) | (raw[i + 2] << 16)) & 0xFFFFF
                v1 = ((raw[i + 2] >> 4) | (raw[i + 3] << 4) | (raw[i + 4] << 12)) & 0xFFFFF
                p.append((DSA_GAMMA1 - v0) % DSA_Q)
                p.append((DSA_GAMMA1 - v1) % DSA_Q)
            y.append(p)
        kappa += DSA_L
        y_hat = [py_dsa_ntt(p) for p in y]
        w = []
        for i in range(DSA_K):
            acc = [0] * 256
            for j in range(DSA_L):
                acc = [(acc[c] + A[i][j][c] * y_hat[j][c]) % DSA_Q for c in range(256)]
            w.append(py_dsa_inv_ntt(acc))
        w1 = [[py_dsa_decompose(x)[0] for x in p] for p in w]
        c_tilde = hashlib.shake_256(mu + py_dsa_w1_encode(w1)).digest(64)
        c_hat = py_dsa_ntt(py_dsa_sample_in_ball(c_tilde))
        z = []
        ok = True
        for j in range(DSA_L):
            cs1 = py_dsa_inv_ntt([(c_hat[c] * s1_hat[j][c]) % DSA_Q for c in range(256)])
            zj = [(y[j][c] + cs1[c]) % DSA_Q for c in range(256)]
            if max(abs(py_dsa_center(x)) for x in zj) >= DSA_GAMMA1 - DSA_BETA:
                ok = False
                break
            z.append(zj)
        if not ok:
            continue
        r0_ok = True
        cs2_all = []
        for i in range(DSA_K):
            cs2 = py_dsa_inv_ntt([(c_hat[c] * s2_hat[i][c]) % DSA_Q for c in range(256)])
            cs2_all.append(cs2)
            for c in range(256):
                _, r0 = py_dsa_decompose(w[i][c] - cs2[c])
                if abs(r0) >= DSA_GAMMA2 - DSA_BETA:
                    r0_ok = False
                    break
            if not r0_ok:
                break
        if not r0_ok:
            continue
        h = []
        h_ok = True
        h_cnt = 0
        for i in range(DSA_K):
            ct0 = py_dsa_inv_ntt([(c_hat[c] * t0_hat[i][c]) % DSA_Q for c in range(256)])
            if max(abs(py_dsa_center(x)) for x in ct0) >= DSA_GAMMA2:
                h_ok = False
                break
            hi = []
            for c in range(256):
                bit = py_dsa_make_hint((-ct0[c]) % DSA_Q, w[i][c] - cs2_all[i][c] + ct0[c])
                hi.append(bit)
                h_cnt += bit
            h.append(hi)
        if not h_ok or h_cnt > DSA_OMEGA:
            continue
        sig = c_tilde + py_dsa_pack_z(z) + py_dsa_pack_h(h)
        assert len(pk) == 2592 and len(sig) == 4627
        return pk, sig


def make_test_vectors():
    vec = {}
    vec["aes_c3_key"] = list(bytes.fromhex("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"))
    vec["aes_c3_pt"] = list(bytes.fromhex("00112233445566778899aabbccddeeff"))
    vec["aes_c3_ct"] = list(bytes.fromhex("8ea2b7ca516745bfeafc49904b496089"))

    vec["gcm_tc15_key"] = list(bytes.fromhex("feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308"))
    vec["gcm_tc15_iv"] = list(bytes.fromhex("cafebabefacedbaddecaf888"))
    vec["gcm_tc15_pt"] = list(bytes.fromhex(
        "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72"
        "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255"
    ))
    vec["gcm_tc15_ct"] = list(bytes.fromhex(
        "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa"
        "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662898015ad"
    ))
    vec["gcm_tc15_tag"] = list(bytes.fromhex("b094dac5d93471bdec1a502270e3cc6c"))

    vec["gcm_tc16_key"] = vec["gcm_tc15_key"]
    vec["gcm_tc16_iv"] = vec["gcm_tc15_iv"]
    vec["gcm_tc16_aad"] = list(bytes.fromhex("feedfacedeadbeeffeedfacedeadbeefabaddad2"))
    vec["gcm_tc16_pt"] = list(bytes.fromhex(
        "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72"
        "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39"
    ))
    vec["gcm_tc16_ct"] = list(bytes.fromhex(
        "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa"
        "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662"
    ))
    vec["gcm_tc16_tag"] = list(bytes.fromhex("76fc6ece0f4e1768cddf8853bb2d551b"))

    rc_ct15, rc_tag15 = ref_aes256_gcm_seal(bytes(vec["gcm_tc15_key"]), bytes(vec["gcm_tc15_iv"]), b"", bytes(vec["gcm_tc15_pt"]))
    assert list(rc_ct15) == vec["gcm_tc15_ct"] and list(rc_tag15) == vec["gcm_tc15_tag"]
    rc_ct16, rc_tag16 = ref_aes256_gcm_seal(bytes(vec["gcm_tc16_key"]), bytes(vec["gcm_tc16_iv"]), bytes(vec["gcm_tc16_aad"]), bytes(vec["gcm_tc16_pt"]))
    assert list(rc_ct16) == vec["gcm_tc16_ct"] and list(rc_tag16) == vec["gcm_tc16_tag"]

    vec["hmac_tc1_key"] = [0x0B] * 20
    vec["hmac_tc1_msg"] = list(b"Hi There")
    vec["hmac_tc2_key"] = list(b"Jefe")
    vec["hmac_tc2_msg"] = list(b"what do ya want for nothing?")
    vec["hmac_long_key"] = [0xAA] * 131
    vec["hkdf_salt"] = list(bytes.fromhex("000102030405060708090a0b0c"))
    vec["hkdf_ikm"] = [0x0B] * 22
    vec["hkdf_info"] = list(bytes.fromhex("f0f1f2f3f4f5f6f7f8f9"))

    vec["kem_d"] = list(bytes(range(32)))
    vec["kem_z"] = list(bytes(range(32, 64)))
    vec["kem_m"] = list(bytes(range(64, 96)))
    ek, dk = py_ml_kem_1024_keygen(bytes(vec["kem_d"]), bytes(vec["kem_z"]))
    ct, ss = py_ml_kem_1024_encaps(ek, bytes(vec["kem_m"]))
    vec["kem_ek"] = list(ek)
    vec["kem_dk"] = list(dk)
    vec["kem_ct"] = list(ct)
    vec["kem_ss"] = list(ss)

    vec["dsa_msg"] = list(b"Brace OS CNSA 2.0 ML-DSA-87")
    dsa_pk, dsa_sig = py_ml_dsa_87_keygen_sign(bytes(range(1, 33)), bytes(vec["dsa_msg"]))
    vec["dsa_pk"] = list(dsa_pk)
    vec["dsa_sig"] = list(dsa_sig)
    return vec


def build_apk_with_pairs(pairs, prefix=b"PK\x03\x04test", cd=b"CD.."):
    body = b""
    for scheme_id, pair_payload in pairs:
        pair_len = 4 + len(pair_payload)
        body += pair_len.to_bytes(8, "little") + scheme_id.to_bytes(4, "little") + pair_payload
    inner_size = len(body) + 8 + 16
    block = (
        inner_size.to_bytes(8, "little")
        + body
        + inner_size.to_bytes(8, "little")
        + b"APK Sig Block 42"
    )
    buf = prefix + block + cd
    return list(buf), len(prefix), len(block), len(prefix) + len(block)


def build_apk_with_scheme(scheme_id, prefix=b"PK\x03\x04test", pair_payload=b"CNSA2SIG", cd=b"CD.."):
    return build_apk_with_pairs([(scheme_id, pair_payload)], prefix=prefix, cd=cd)


def py_apk_sections_sha384(apk_bytes, block_off, cd_off, signer_cert, app_id=7, version_code=1):
    h = hashlib.sha384()
    h.update(b"BRAPK001")
    h.update(app_id.to_bytes(4, "little"))
    h.update(version_code.to_bytes(8, "little"))
    h.update(len(signer_cert).to_bytes(8, "little"))
    h.update(signer_cert)
    h.update(block_off.to_bytes(8, "little"))
    h.update(apk_bytes[:block_off])
    h.update((len(apk_bytes) - cd_off).to_bytes(8, "little"))
    h.update(apk_bytes[cd_off:])
    return h.digest()


def build_signed_apk(prefix=b"PK\x03\x04valid", cd=b"CD..", app_id=7, version_code=1):
    placeholder_payload = b"\x00" * (2592 + 4627)
    apk_ph, off, sz, cd_off = build_apk_with_scheme(0x42525051, prefix=prefix, pair_payload=placeholder_payload, cd=cd)
    pk0, _sig0 = py_ml_dsa_87_keygen_sign(bytes(range(10, 42)), b"init")
    apk_digest = py_apk_sections_sha384(bytes(apk_ph), off, cd_off, pk0, app_id=app_id, version_code=version_code)
    apk_pk, apk_sig = py_ml_dsa_87_keygen_sign(bytes(range(10, 42)), apk_digest)
    assert apk_pk == pk0
    apk_raw = bytearray(apk_ph)
    payload_off = off + 8 + 8 + 4
    apk_raw[payload_off:payload_off + 2592] = apk_pk
    apk_raw[payload_off + 2592:payload_off + 2592 + 4627] = apk_sig
    return list(apk_raw), off, sz, cd_off, list(apk_pk), list(apk_sig)


def run_all_vectors(ks, tls, loc, vec):
    assert ks.call("aes256_encrypt_block", [vec["aes_c3_key"], vec["aes_c3_pt"]]) == vec["aes_c3_ct"]
    assert ks.call("aes256_decrypt_block", [vec["aes_c3_key"], vec["aes_c3_ct"]]) == vec["aes_c3_pt"]

    ct15 = [0] * len(vec["gcm_tc15_pt"])
    t15 = ks.call("aes256_gcm_seal_detached", [vec["gcm_tc15_key"], vec["gcm_tc15_iv"], [], vec["gcm_tc15_pt"], ct15])
    assert t15 == StvVariant("Option", "Some", vec["gcm_tc15_tag"])
    assert ct15 == vec["gcm_tc15_ct"]
    pt15 = [0] * len(ct15)
    assert ks.call("aes256_gcm_open_detached", [vec["gcm_tc15_key"], vec["gcm_tc15_iv"], [], ct15, vec["gcm_tc15_tag"], pt15])
    assert pt15 == vec["gcm_tc15_pt"]

    ct16 = [0] * len(vec["gcm_tc16_pt"])
    t16 = ks.call("aes256_gcm_seal_detached", [vec["gcm_tc16_key"], vec["gcm_tc16_iv"], vec["gcm_tc16_aad"], vec["gcm_tc16_pt"], ct16])
    assert t16 == StvVariant("Option", "Some", vec["gcm_tc16_tag"])
    assert ct16 == vec["gcm_tc16_ct"]
    pt16 = [0xAA] * len(ct16)
    bad_tag = list(vec["gcm_tc16_tag"])
    bad_tag[0] ^= 1
    assert not ks.call("aes256_gcm_open_detached", [vec["gcm_tc16_key"], vec["gcm_tc16_iv"], vec["gcm_tc16_aad"], ct16, bad_tag, pt16])
    assert all(b == 0 for b in pt16)
    pt16_ok = [0] * len(ct16)
    assert ks.call("aes256_gcm_open_detached", [vec["gcm_tc16_key"], vec["gcm_tc16_iv"], vec["gcm_tc16_aad"], ct16, vec["gcm_tc16_tag"], pt16_ok])
    assert pt16_ok == vec["gcm_tc16_pt"]
    bad_aad = list(vec["gcm_tc16_aad"])
    bad_aad[0] ^= 1
    assert not ks.call("aes256_gcm_open_detached", [vec["gcm_tc16_key"], vec["gcm_tc16_iv"], bad_aad, ct16, vec["gcm_tc16_tag"], pt16_ok])
    assert all(b == 0 for b in pt16_ok)

    assert ks.call("is_allowed_cnsa2_key_alg", [ks.consts["KEY_ALG_CNSA2_AES_256_GCM"]])
    assert ks.call("is_allowed_cnsa2_key_alg", [ks.consts["KEY_ALG_CNSA2_ML_DSA_87"]])
    assert not ks.call("is_allowed_cnsa2_key_alg", [0x1303])
    assert ks.call("validate_cnsa2_symmetric_key", [0x1303, [1] * 32]) == StvVariant("Result", "Err", StvVariant("KeyError", "ClassicalCryptoForbidden", None))
    assert ks.call("validate_cnsa2_symmetric_key", [ks.consts["KEY_ALG_CNSA2_AES_256_GCM"], [1] * 16]).tag == "Err"
    assert ks.call("validate_cnsa2_symmetric_key", [ks.consts["KEY_ALG_CNSA2_AES_256_GCM"], [1] * 32]).tag == "Ok"

    v = ks.call("vault_new", [1])
    assert ks.call("transition_lock_state", [v, ks.consts["LOCK_STATE_UNLOCKED"], True]).tag == "Ok"
    assert ks.call("create_key_slot_with_alg", [v, 0x001D, 1, 2, False, 32, 1, 2, 3, 4]) == StvVariant("Result", "Err", StvVariant("KeyError", "ClassicalCryptoForbidden", None))
    cap = ks.call("create_key_slot", [v, 1, 2, False, 11, 22, 33, 44]).value
    ct_v = [0] * 19
    nonce_box = [ks.call("empty_aead_nonce_96", [])]
    tag_box = [[0] * 16]
    nonce_ref = StvRef(lambda: nonce_box[0], lambda val: nonce_box.__setitem__(0, val))
    tag_ref = StvRef(lambda: tag_box[0], lambda val: tag_box.__setitem__(0, val))
    assert ks.call("vault_seal_aead", [v, cap, [1, 2, 3], list(range(19)), ct_v, nonce_ref, tag_ref]).tag == "Ok"
    assert ks.call("vault_seal_aead", [v, cap, [1, 2, 3], list(range(19)), [0] * 18, nonce_ref, tag_ref]) == StvVariant("Result", "Err", StvVariant("KeyError", "BufferLengthMismatch", None))
    assert ks.call("create_key_slot_with_alg", [v, ks.consts["KEY_ALG_CNSA2_ML_DSA_87"], 1, ks.consts["KEY_PURPOSE_SIGN"], False, 16, 1, 2, 3, 4]) == StvVariant("Result", "Err", StvVariant("KeyError", "WeakKey", None))
    assert ks.call("create_key_slot_with_alg", [v, ks.consts["KEY_ALG_CNSA2_ML_DSA_87"], 1, ks.consts["KEY_PURPOSE_FBE_WRAP"], False, 32, 1, 2, 3, 4]) == StvVariant("Result", "Err", StvVariant("KeyError", "PurposeMismatch", None))
    assert ks.call("create_key_slot_with_alg", [v, ks.consts["KEY_ALG_CNSA2_ML_DSA_87"], 1, ks.consts["KEY_PURPOSE_SEAL_AEAD"], False, 32, 1, 2, 3, 4]) == StvVariant("Result", "Err", StvVariant("KeyError", "PurposeMismatch", None))
    assert ks.call("create_key_slot_with_alg", [v, ks.consts["KEY_ALG_CNSA2_AES_256_GCM"], 1, ks.consts["KEY_PURPOSE_SIGN"], False, 32, 1, 2, 3, 4]) == StvVariant("Result", "Err", StvVariant("KeyError", "PurposeMismatch", None))
    pt_v = [0] * 19
    assert ks.call("vault_open_aead", [v, cap, nonce_box[0], [1, 2, 3], ct_v, tag_box[0], pt_v]) == StvVariant("Result", "Ok", True)
    assert pt_v == list(range(19))
    assert ks.call("vault_open_aead", [v, cap, nonce_box[0], [1, 2, 3], ct_v, tag_box[0], [0] * 18]) == StvVariant("Result", "Err", StvVariant("KeyError", "BufferLengthMismatch", None))
    assert ks.call("vault_open_aead", [v, cap, nonce_box[0], [1, 2, 3], ct_v, tag_box[0], [0x55] * 18]) == StvVariant("Result", "Err", StvVariant("KeyError", "BufferLengthMismatch", None))
    mismatch_pt = [0xAA] * 5
    assert not ks.call("aes256_gcm_open_detached", [vec["gcm_tc16_key"], vec["gcm_tc16_iv"], vec["gcm_tc16_aad"], vec["gcm_tc16_ct"], vec["gcm_tc16_tag"], mismatch_pt])
    assert all(b == 0 for b in mismatch_pt)

    fbe_cap = ks.call("create_key_slot", [v, 2, ks.consts["KEY_PURPOSE_FBE_WRAP"], True, 0x1122334455667788, 0x99AABBCCDDEEFF00, 0x0102030405060708, 0x1020304050607080]).value
    dek_pt = list(range(32, 64))
    dek_ct = [0] * 32
    fbe_nonce_box = [ks.call("empty_aead_nonce_96", [])]
    fbe_tag_box = [[0] * 16]
    fbe_nr = StvRef(lambda: fbe_nonce_box[0], lambda val: fbe_nonce_box.__setitem__(0, val))
    fbe_tr = StvRef(lambda: fbe_tag_box[0], lambda val: fbe_tag_box.__setitem__(0, val))
    assert ks.call("seal_fbe_dek", [v, fbe_cap, True, [9, 8, 7], dek_pt, dek_ct, fbe_nr, fbe_tr]) == StvVariant("Result", "Ok", None)
    assert dek_ct != dek_pt
    assert ks.call("seal_fbe_dek", [v, fbe_cap, False, [9, 8, 7], dek_pt, dek_ct, fbe_nr, fbe_tr]) == StvVariant("Result", "Err", StvVariant("KeyError", "FbeClassMismatch", None))
    dek_out = [0] * 32
    assert ks.call("open_fbe_dek", [v, fbe_cap, True, fbe_nonce_box[0], [9, 8, 7], dek_ct, fbe_tag_box[0], dek_out]) == StvVariant("Result", "Ok", True)
    assert dek_out == dek_pt
    assert ks.call("revoke_key_slot", [v, fbe_cap.slot_idx]).tag == "Ok"
    assert v.slots[fbe_cap.slot_idx].key_w0 == 0 and v.slots[fbe_cap.slot_idx].key_w3 == 0
    assert ks.call("open_fbe_dek", [v, fbe_cap, True, fbe_nonce_box[0], [9, 8, 7], dek_ct, fbe_tag_box[0], dek_out]) == StvVariant("Result", "Err", StvVariant("KeyError", "SlotEmpty", None))
    ks.call("emergency_wipe_vault", [v])
    assert v.lock_state == ks.consts["LOCK_STATE_EMERGENCY_WIPED"]
    assert all(s.key_w0 == 0 and s.key_w1 == 0 and s.key_w2 == 0 and s.key_w3 == 0 for s in v.slots)

    for msg in (b"", b"abc", b"a" * 111, b"a" * 112, b"b" * 200):
        assert tls.call("sha384_digest", [list(msg)]) == list(hashlib.sha384(msg).digest())
        assert loc.call("sha384_bytes", [list(msg)]) == list(hashlib.sha384(msg).digest())
        assert loc.call("sha512_bytes", [list(msg)]) == list(hashlib.sha512(msg).digest())

    assert tls.call("hmac_sha384", [vec["hmac_tc1_key"], vec["hmac_tc1_msg"]]) == list(hmac.new(bytes(vec["hmac_tc1_key"]), bytes(vec["hmac_tc1_msg"]), hashlib.sha384).digest())
    assert tls.call("hmac_sha384", [vec["hmac_tc2_key"], vec["hmac_tc2_msg"]]) == list(hmac.new(bytes(vec["hmac_tc2_key"]), bytes(vec["hmac_tc2_msg"]), hashlib.sha384).digest())
    assert tls.call("hmac_sha384", [vec["hmac_long_key"], vec["hmac_tc2_msg"]]) == list(hmac.new(bytes(vec["hmac_long_key"]), bytes(vec["hmac_tc2_msg"]), hashlib.sha384).digest())

    prk = list(hmac.new(bytes(vec["hkdf_salt"]), bytes(vec["hkdf_ikm"]), hashlib.sha384).digest())
    assert tls.call("hkdf_extract_sha384", [vec["hkdf_salt"], vec["hkdf_ikm"]]) == prk
    assert tls.call("hkdf_extract_sha384", [[], vec["hkdf_ikm"]]) == list(hmac.new(b"\x00" * 48, bytes(vec["hkdf_ikm"]), hashlib.sha384).digest())
    okm = [0] * 64
    assert tls.call("hkdf_expand_sha384", [prk, vec["hkdf_info"], okm])
    t1 = hmac.new(bytes(prk), bytes(vec["hkdf_info"]) + b"\x01", hashlib.sha384).digest()
    t2 = hmac.new(bytes(prk), t1 + bytes(vec["hkdf_info"]) + b"\x02", hashlib.sha384).digest()
    assert okm == list((t1 + t2)[:64])
    assert not tls.call("hkdf_expand_sha384", [prk, vec["hkdf_info"], [0] * 12241])

    lbl_out = [0] * 48
    assert tls.call("tls13_hkdf_expand_label_sha384", [prk, list(b"derived"), [], lbl_out])
    info_lbl = (48).to_bytes(2, "big") + bytes([13]) + b"tls13 derived\x00\x01"
    assert lbl_out == list(hmac.new(bytes(prk), info_lbl, hashlib.sha384).digest())

    conn = tls.call("tls13_new_client", [])
    assert tls.call("tls13_check_cnsa2_suite", [conn, 0x1302, 0x0202, 0x0906]).tag == "Ok"
    for bad_cs in (0x1301, 0x1303):
        c2 = tls.call("tls13_new_client", [])
        res = tls.call("tls13_check_cnsa2_suite", [c2, bad_cs, 0x0202, 0x0906])
        assert res == StvVariant("Result", "Err", StvVariant("TlsError", "ClassicalCryptoForbidden", None))
        assert tls.call("tls13_is_aborted", [c2])
    for bad_g in (0x001D, 0x0017):
        c2 = tls.call("tls13_new_client", [])
        res = tls.call("tls13_check_cnsa2_suite", [c2, 0x1302, bad_g, 0x0906])
        assert res == StvVariant("Result", "Err", StvVariant("TlsError", "ClassicalCryptoForbidden", None))
        assert tls.call("tls13_is_aborted", [c2])
    for bad_s in (0x0807, 0x0804):
        c2 = tls.call("tls13_new_client", [])
        res = tls.call("tls13_check_cnsa2_suite", [c2, 0x1302, 0x0202, bad_s])
        assert res == StvVariant("Result", "Err", StvVariant("TlsError", "ClassicalCryptoForbidden", None))
        assert tls.call("tls13_is_aborted", [c2])

    ek_out = [0] * 1568
    dk_out = [0] * 3168
    tls.call("ml_kem_1024_keygen_deterministic", [vec["kem_d"], vec["kem_z"], ek_out, dk_out])
    assert ek_out == vec["kem_ek"]
    assert dk_out == vec["kem_dk"]
    ct_out = [0] * 1568
    ss_out = [0] * 32
    assert tls.call("ml_kem_1024_encaps_deterministic", [ek_out, vec["kem_m"], ct_out, ss_out])
    assert ct_out == vec["kem_ct"]
    assert ss_out == vec["kem_ss"]
    ss_dec = [0] * 32
    assert tls.call("ml_kem_1024_decaps", [dk_out, ct_out, ss_dec])
    assert ss_dec == vec["kem_ss"]
    bad_ek = list(ek_out)
    bad_ek[0] = 0x01
    bad_ek[1] = 0x0D
    assert not tls.call("ml_kem_1024_encaps_deterministic", [bad_ek, vec["kem_m"], ct_out, ss_out])
    bad_ct = list(ct_out)
    bad_ct[5] ^= 0x01
    ss_rej = [0] * 32
    assert tls.call("ml_kem_1024_decaps", [dk_out, bad_ct, ss_rej])
    assert ss_rej == list(hashlib.shake_256(bytes(vec["kem_z"]) + bytes(bad_ct)).digest(32))

    assert loc.call("ml_dsa_87_verify_strict", [vec["dsa_pk"], vec["dsa_msg"], vec["dsa_sig"]])
    bad_sig = list(vec["dsa_sig"])
    bad_sig[0] ^= 1
    assert not loc.call("ml_dsa_87_verify_strict", [vec["dsa_pk"], vec["dsa_msg"], bad_sig])
    bad_msg = list(vec["dsa_msg"])
    bad_msg[0] ^= 1
    assert not loc.call("ml_dsa_87_verify_strict", [vec["dsa_pk"], bad_msg, vec["dsa_sig"]])
    bad_h = [0] * 83
    bad_h[82] = 76
    assert not loc.call("ml_dsa_hint_bit_unpack", [bad_h, [0] * 2048])
    bad_h2 = [0] * 83
    bad_h2[0] = 5
    bad_h2[1] = 5
    bad_h2[75] = 2
    for i in range(76, 83):
        bad_h2[i] = 2
    assert not loc.call("ml_dsa_hint_bit_unpack", [bad_h2, [0] * 2048])
    bad_h3 = [0] * 83
    bad_h3[10] = 1
    assert not loc.call("ml_dsa_hint_bit_unpack", [bad_h3, [0] * 2048])
    z_bad = list(vec["dsa_sig"])
    v0 = 524288 - 524168
    z_bad[64] = v0 & 0xFF
    z_bad[65] = (v0 >> 8) & 0xFF
    z_bad[66] = (z_bad[66] & 0xF0) | ((v0 >> 16) & 0x0F)
    assert not loc.call("ml_dsa_87_verify_strict", [vec["dsa_pk"], vec["dsa_msg"], z_bad])

    bnd_msg = list(b"Brace OS CNSA 2.0 Local Bundle")
    bnd_digest = hashlib.sha384(
        b"BREDBND1"
        + (7).to_bytes(4, "little")
        + (1).to_bytes(8, "little")
        + len(bnd_msg).to_bytes(8, "little")
        + bytes(bnd_msg)
    ).digest()
    bnd_pk, bnd_sig = py_ml_dsa_87_keygen_sign(bytes(range(2, 34)), bnd_digest)
    bundle = (
        list(loc.consts["LOCAL_DEV_BUNDLE_MAGIC"].to_bytes(8, "little"))
        + list(loc.consts["CNSA2_ML_DSA_87_SCHEME_ID"].to_bytes(4, "little"))
        + list(bnd_pk)
        + list(bnd_sig)
        + bnd_msg
    )
    bres = loc.call("verify_local_mldsa87_bundle", [7, 1, bundle])
    assert bres.tag == "Ok"
    assert loc.call("verified_pkg_signer_digest", [bres.value]) == list(hashlib.sha384(bnd_pk).digest())
    assert loc.call("verify_local_mldsa87_bundle", [8, 1, bundle]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "SignatureNotVerified", None))
    assert loc.call("verify_local_mldsa87_bundle", [7, 2, bundle]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "SignatureNotVerified", None))
    empty_bundle = (
        list(loc.consts["LOCAL_DEV_BUNDLE_MAGIC"].to_bytes(8, "little"))
        + list(loc.consts["CNSA2_ML_DSA_87_SCHEME_ID"].to_bytes(4, "little"))
        + list(bnd_pk)
        + list(bnd_sig)
    )
    assert loc.call("verify_local_mldsa87_bundle", [7, 1, empty_bundle]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "BundleTooSmall", None))
    janus_bnd_payload = list(b"\x64\x65\x78\x0a035\x00")
    janus_bnd_digest = hashlib.sha384(
        b"BREDBND1"
        + (7).to_bytes(4, "little")
        + (1).to_bytes(8, "little")
        + len(janus_bnd_payload).to_bytes(8, "little")
        + bytes(janus_bnd_payload)
    ).digest()
    jb_pk, jb_sig = py_ml_dsa_87_keygen_sign(bytes(range(4, 36)), janus_bnd_digest)
    janus_bundle = (
        list(loc.consts["LOCAL_DEV_BUNDLE_MAGIC"].to_bytes(8, "little"))
        + list(loc.consts["CNSA2_ML_DSA_87_SCHEME_ID"].to_bytes(4, "little"))
        + list(jb_pk)
        + list(jb_sig)
        + janus_bnd_payload
    )
    assert loc.call("verify_local_mldsa87_bundle", [7, 1, janus_bundle]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "JanusPolyglotDetected", None))

    for classical_id in (0x7109871A, 0xF05368C0, 0x42524544):
        cb = list(loc.consts["LOCAL_DEV_BUNDLE_MAGIC"].to_bytes(8, "little")) + list(classical_id.to_bytes(4, "little"))
        assert loc.call("verify_local_mldsa87_bundle", [7, 1, cb]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "ClassicalCryptoForbidden", None))
        apk_c, off_c, sz_c, cd_c = build_apk_with_scheme(classical_id)
        assert loc.call("validate_apk_sig_block_adjacent_to_cd", [apk_c, off_c, sz_c, cd_c]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "ClassicalCryptoForbidden", None))

    assert tls.call("ml_kem_compress", [100, 0]) == 0
    assert tls.call("ml_kem_compress", [100, 13]) == 0
    assert tls.call("ml_kem_decompress", [100, 0]) == 0
    assert tls.call("ml_kem_decompress", [100, 13]) == 0
    bad_h4 = [0] * 83
    bad_h4[0] = 0
    bad_h4[1] = 1
    bad_h4[75] = 2
    bad_h4[76] = 1
    for i in range(77, 83):
        bad_h4[i] = 2
    assert not loc.call("ml_dsa_hint_bit_unpack", [bad_h4, [0] * 2048])
    z_neg = list(vec["dsa_sig"])
    vn = 524288 + 524168
    z_neg[64] = vn & 0xFF
    z_neg[65] = (vn >> 8) & 0xFF
    z_neg[66] = (z_neg[66] & 0xF0) | ((vn >> 16) & 0x0F)
    assert not loc.call("ml_dsa_87_verify_strict", [vec["dsa_pk"], vec["dsa_msg"], z_neg])
    assert loc.call("ml_dsa_use_hint", [1, 8380416]) == 15
    assert loc.call("ml_dsa_use_hint", [0, 8380416]) == 0
    assert loc.call("ml_dsa_use_hint", [1, 261888 * 2 + 1]) == 2
    assert loc.call("ml_dsa_use_hint", [1, 261888 * 2]) == 0
    janus_apk, j_off, j_sz, j_cd = build_apk_with_scheme(0x42525051, prefix=b"\x64\x65\x78\x0a035\x00")
    assert loc.call("validate_apk_sig_block_adjacent_to_cd", [janus_apk, j_off, j_sz, j_cd]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "JanusPolyglotDetected", None))
    assert loc.call("verify_local_apk_package", [7, 1, janus_apk, j_off, j_sz, j_cd, vec["dsa_pk"], vec["dsa_sig"]]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "JanusPolyglotDetected", None))
    odex_apk, o_off, o_sz, o_cd = build_apk_with_scheme(0x42525051, prefix=b"\x64\x65\x79\x0a036\x00")
    assert loc.call("check_not_janus_polyglot", [odex_apk]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "JanusPolyglotDetected", None))
    unk_apk, u_off, u_sz, u_cd = build_apk_with_scheme(0x1B93AD61)
    assert loc.call("validate_apk_sig_block_adjacent_to_cd", [unk_apk, u_off, u_sz, u_cd]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "InvalidSchemeId", None))
    dup_apk, d_off, d_sz, d_cd = build_apk_with_pairs([(0x42525051, b"AAAAAAAA"), (0x42525051, b"BBBBBBBB")])
    assert loc.call("validate_apk_sig_block_adjacent_to_cd", [dup_apk, d_off, d_sz, d_cd]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "MalformedSigBlock", None))

    dummy_apk, dm_off, dm_sz, dm_cd = build_apk_with_scheme(0x42525051, prefix=b"PK\x03\x04valid")
    assert loc.call("verify_local_apk_package", [7, 1, dummy_apk, dm_off, dm_sz, dm_cd, vec["dsa_pk"], vec["dsa_sig"]]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "MalformedSigBlock", None))
    apk_ok, ok_off, ok_sz, ok_cd, apk_pk, apk_sig = build_signed_apk()
    ares = loc.call("verify_local_apk_package", [7, 1, apk_ok, ok_off, ok_sz, ok_cd, apk_pk, apk_sig])
    assert ares.tag == "Ok"
    assert loc.call("verify_local_apk_package", [8, 1, apk_ok, ok_off, ok_sz, ok_cd, apk_pk, apk_sig]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "SignatureNotVerified", None))
    assert loc.call("verify_local_apk_package", [7, 2, apk_ok, ok_off, ok_sz, ok_cd, apk_pk, apk_sig]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "SignatureNotVerified", None))
    tamper_cd = list(apk_ok)
    tamper_cd[-1] ^= 0xFF
    assert loc.call("verify_local_apk_package", [7, 1, tamper_cd, ok_off, ok_sz, ok_cd, apk_pk, apk_sig]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "SignatureNotVerified", None))
    tamper_blk = list(apk_ok)
    tamper_blk[ok_off + 20] ^= 0x01
    assert loc.call("verify_local_apk_package", [7, 1, tamper_blk, ok_off, ok_sz, ok_cd, apk_pk, apk_sig]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "SignatureNotVerified", None))

    assert tls.consts["TLS_MAX_RECORD_SEQ"] == (1 << 24)
    hs_over = [22, 0x03, 0x03, 0x40, 0x01] + [0] * 16385
    assert tls.call("parse_tls_record_header", [hs_over]) == StvVariant("Result", "Err", StvVariant("TlsError", "InvalidRecordLength", None))
    hs_ok = [22, 0x03, 0x03, 0x40, 0x00] + [0] * 16384
    assert tls.call("parse_tls_record_header", [hs_ok]).tag == "Ok"
    app_ok_hdr = [23, 0x03, 0x03, 0x41, 0x00] + [0] * 16640
    assert tls.call("parse_tls_record_header", [app_ok_hdr]).tag == "Ok"

    def py_hkdf_expand_label_384(sec, lbl, ctx_b, out_len):
        info = out_len.to_bytes(2, "big") + bytes([6 + len(lbl)]) + b"tls13 " + lbl + bytes([len(ctx_b)]) + ctx_b
        out_b = b""
        prev = b""
        ctr = 1
        while len(out_b) < out_len:
            prev = hmac.new(sec, prev + info + bytes([ctr]), hashlib.sha384).digest()
            out_b += prev
            ctr += 1
        return out_b[:out_len]

    tc = tls.call("tls13_new_client", [])
    ch_bytes = list(b"\x01\x00\x00\x08clienthl")
    assert tls.call("tls13_transcript_absorb", [tc, ch_bytes]).tag == "Ok"
    assert tls.call("tls13_send_client_hello", [tc]).tag == "Ok"
    srv_rand = list(range(32))
    assert tls.call("tls13_on_server_hello_cnsa2", [tc, 0x0304, 0x1302, 0x0202, srv_rand]).tag == "Ok"
    sh_bytes = list(b"\x02\x00\x00\x08serverhl")
    assert tls.call("tls13_transcript_absorb", [tc, sh_bytes]).tag == "Ok"
    th_sh = bytes(tls.call("tls13_transcript_hash", [tc]))
    assert tls.call("tls13_derive_handshake_keys_kem_decaps", [tc, dk_out, ct_out]).tag == "Ok"
    assert tls.call("tls13_on_encrypted_extensions", [tc, True]).tag == "Ok"
    assert tls.call("tls13_on_certificate", [tc, True, True]).tag == "Ok"
    th_cv = bytes(tls.call("tls13_transcript_hash", [tc]))
    cv_msg = (b"\x20" * 64) + b"TLS 1.3, server CertificateVerify\x00" + th_cv
    cv_pk, cv_sig = py_ml_dsa_87_keygen_sign(bytes(range(3, 35)), cv_msg)
    assert tls.call("tls13_verify_cert_verify_mldsa87", [tc, 0x0906, list(cv_pk), list(cv_sig)]).tag == "Ok"
    th_sf = bytes(tls.call("tls13_transcript_hash", [tc]))
    early_s = hmac.new(b"\x00" * 48, b"\x00" * 48, hashlib.sha384).digest()
    der_e = py_hkdf_expand_label_384(early_s, b"derived", hashlib.sha384(b"").digest(), 48)
    hs_s = hmac.new(der_e, bytes(vec["kem_ss"]), hashlib.sha384).digest()
    s_hs = py_hkdf_expand_label_384(hs_s, b"s hs traffic", th_sh, 48)
    s_fin_k = py_hkdf_expand_label_384(s_hs, b"finished", b"", 48)
    sf_mac = hmac.new(s_fin_k, th_sf, hashlib.sha384).digest()
    assert tls.call("tls13_verify_server_finished_hmac", [tc, list(sf_mac)]).tag == "Ok"
    assert tc.state == tls.consts["TLS_STATE_WAIT_CLIENT_FINISHED"]
    assert not tc.client_finished_sent
    tc_probe1 = clone_val(tc)
    assert tls.call("tls13_accept_app_read", [tc_probe1, 32]) == StvVariant("Result", "Err", StvVariant("TlsError", "InvalidState", None))
    tc_probe2 = clone_val(tc)
    assert tls.call("tls13_on_rx_key_update", [tc_probe2]) == StvVariant("Result", "Err", StvVariant("TlsError", "InvalidState", None))
    tc_probe3 = clone_val(tc)
    assert tls.call("tls13_on_close_notify", [tc_probe3]) == StvVariant("Result", "Err", StvVariant("TlsError", "InvalidState", None))

    cf_mac = [0] * 48
    assert tls.call("tls13_compute_client_finished_hmac", [tc, cf_mac]).tag == "Ok"
    assert tc.state == tls.consts["TLS_STATE_CONNECTED"] and tc.client_finished_sent
    assert all(b == 0 for b in tc.handshake_secret)

    rec_buf = [0] * 128
    enc_res = tls.call("tls13_encrypt_app_record", [tc, list(b"brace-tls13-ok"), 23, rec_buf])
    assert enc_res.tag == "Ok"
    rec_len = enc_res.value
    peer_rx = clone_val(tc)
    peer_rx.rx_key = list(tc.tx_key)
    peer_rx.rx_iv = list(tc.tx_iv)
    peer_rx.rx_seq = 0
    dec_pt = [0] * 64
    ity = [0]
    ity_ref = StvRef(lambda: ity[0], lambda val: ity.__setitem__(0, val))
    dec_res = tls.call("tls13_decrypt_app_record", [peer_rx, rec_buf[:rec_len], dec_pt, ity_ref])
    assert dec_res == StvVariant("Result", "Ok", 14)
    assert dec_pt[:14] == list(b"brace-tls13-ok") and ity[0] == 23

    old_tx_k = list(tc.tx_key)
    assert tls.call("tls13_on_tx_key_update", [tc]) == StvVariant("Result", "Ok", 1)
    assert tc.tx_key != old_tx_k
    old_rx_k = list(tc.rx_key)
    assert tls.call("tls13_on_rx_key_update", [tc]) == StvVariant("Result", "Ok", 1)
    assert tc.rx_key != old_rx_k

    assert tls.call("tls13_on_close_notify", [tc]).tag == "Ok"
    assert tc.state == tls.consts["TLS_STATE_CLOSED"]
    assert all(b == 0 for b in tc.tx_key) and all(b == 0 for b in tc.rx_key)
    assert tls.call("tls13_check_cnsa2_suite", [tc, 0x1301, 0x0202, 0x0906]) == StvVariant("Result", "Err", StvVariant("TlsError", "Closed", None))
    assert tc.state == tls.consts["TLS_STATE_CLOSED"]

    reg = loc.call("empty_app_registry", [])
    loc.call("registry_init", [reg])
    perms = loc.call("empty_perm_table", [])
    loc.call("perm_table_init", [perms])
    pickers = loc.call("empty_picker_table", [])
    loc.call("picker_table_init", [pickers])
    assert loc.call("local_install_or_reinstall", [reg, perms, pickers, bres.value, True]).tag == "Ok"
    gen1 = loc.call("lookup_installed_app", [reg, 7]).value.data_dir_gen
    assert loc.call("local_uninstall_app", [reg, perms, pickers, 7]).tag == "Ok"
    bnd_digest2 = hashlib.sha384(
        b"BREDBND1"
        + (7).to_bytes(4, "little")
        + (2).to_bytes(8, "little")
        + len(bnd_msg).to_bytes(8, "little")
        + bytes(bnd_msg)
    ).digest()
    bnd_pk2, bnd_sig2 = py_ml_dsa_87_keygen_sign(bytes(range(2, 34)), bnd_digest2)
    bundle2 = (
        list(loc.consts["LOCAL_DEV_BUNDLE_MAGIC"].to_bytes(8, "little"))
        + list(loc.consts["CNSA2_ML_DSA_87_SCHEME_ID"].to_bytes(4, "little"))
        + list(bnd_pk2)
        + list(bnd_sig2)
        + bnd_msg
    )
    bres2 = loc.call("verify_local_mldsa87_bundle", [7, 2, bundle2])
    assert bres2.tag == "Ok"
    assert loc.call("local_install_or_reinstall", [reg, perms, pickers, bres2.value, True]).tag == "Ok"
    assert loc.call("lookup_installed_app", [reg, 7]).value.data_dir_gen > gen1


def run_mutants(vec):
    ks_src = read_text(KEYSTORE_STV)
    tls_src = read_text(TLS13_STV)
    loc_src = read_text(LOCAL_STV)
    base_ks = make_interpreter(ks_src)
    base_loc = make_interpreter(loc_src)

    def mutate(src, old, new):
        assert old in src, f"Mutant target not found: {old!r}"
        return src.replace(old, new, 1)

    def check_mut(src, old, new, test_fn):
        imp = {"keystore_crypto": base_ks, "local_pkg_perm": base_loc} if src is tls_src else None
        m = make_interpreter(mutate(src, old, new), imports=imp)
        try:
            test_fn(m)
            return False
        except AssertionError:
            return True
        except Exception:
            return True

    def t_aes_enc(m):
        assert m.call("aes256_encrypt_block", [vec["aes_c3_key"], vec["aes_c3_pt"]]) == vec["aes_c3_ct"]

    def t_aes_dec(m):
        assert m.call("aes256_decrypt_block", [vec["aes_c3_key"], vec["aes_c3_ct"]]) == vec["aes_c3_pt"]

    def t_gcm_seal(m):
        ct = [0] * len(vec["gcm_tc16_pt"])
        t = m.call("aes256_gcm_seal_detached", [vec["gcm_tc16_key"], vec["gcm_tc16_iv"], vec["gcm_tc16_aad"], vec["gcm_tc16_pt"], ct])
        assert t == StvVariant("Option", "Some", vec["gcm_tc16_tag"]) and ct == vec["gcm_tc16_ct"]

    def t_gcm_open_rej(m):
        pt = [0x55] * len(vec["gcm_tc16_ct"])
        bt = list(vec["gcm_tc16_tag"])
        bt[0] ^= 1
        assert not m.call("aes256_gcm_open_detached", [vec["gcm_tc16_key"], vec["gcm_tc16_iv"], vec["gcm_tc16_aad"], vec["gcm_tc16_ct"], bt, pt])
        assert all(x == 0 for x in pt)

    def t_gcm_aad(m):
        ct = [0] * len(vec["gcm_tc16_pt"])
        t = m.call("aes256_gcm_seal_detached", [vec["gcm_tc16_key"], vec["gcm_tc16_iv"], vec["gcm_tc16_aad"], vec["gcm_tc16_pt"], ct])
        assert t == StvVariant("Option", "Some", vec["gcm_tc16_tag"]) and ct == vec["gcm_tc16_ct"]
        pt = [0] * len(vec["gcm_tc16_ct"])
        ba = list(vec["gcm_tc16_aad"])
        ba[0] ^= 1
        assert not m.call("aes256_gcm_open_detached", [vec["gcm_tc16_key"], vec["gcm_tc16_iv"], ba, vec["gcm_tc16_ct"], vec["gcm_tc16_tag"], pt])

    def t_ks_alg(m):
        assert not m.call("is_allowed_cnsa2_key_alg", [0x1303])
        assert m.call("validate_cnsa2_symmetric_key", [0x1303, [1] * 32]) == StvVariant("Result", "Err", StvVariant("KeyError", "ClassicalCryptoForbidden", None))
        assert m.call("validate_cnsa2_symmetric_key", [0x434E0001, [1] * 16]).tag == "Err"

    def t_ks_ct(m):
        a = [1] * 16
        b = [1] * 16
        b[15] = 2
        assert m.call("ct_tag_eq_16", [a, a])
        assert not m.call("ct_tag_eq_16", [a, b])

    def t_tls_fw(m):
        c = m.call("tls13_new_client", [])
        assert m.call("tls13_check_cnsa2_suite", [c, 0x1301, 0x0202, 0x0906]).tag == "Err"
        assert m.call("tls13_is_aborted", [c])
        c2 = m.call("tls13_new_client", [])
        assert m.call("tls13_check_cnsa2_suite", [c2, 0x1302, 0x001D, 0x0906]).tag == "Err"
        c3 = m.call("tls13_new_client", [])
        assert m.call("tls13_check_cnsa2_suite", [c3, 0x1302, 0x0202, 0x0807]).tag == "Err"

    def t_tls_sha384(m):
        assert m.call("sha384_digest", [list(b"abc")]) == list(hashlib.sha384(b"abc").digest())
        assert m.call("sha384_digest", [list(b"a" * 111)]) == list(hashlib.sha384(b"a" * 111).digest())
        assert m.call("sha384_digest", [list(b"a" * 112)]) == list(hashlib.sha384(b"a" * 112).digest())

    def t_tls_hmac(m):
        assert m.call("hmac_sha384", [vec["hmac_tc2_key"], vec["hmac_tc2_msg"]]) == list(hmac.new(bytes(vec["hmac_tc2_key"]), bytes(vec["hmac_tc2_msg"]), hashlib.sha384).digest())
        assert m.call("hmac_sha384", [vec["hmac_long_key"], vec["hmac_tc2_msg"]]) == list(hmac.new(bytes(vec["hmac_long_key"]), bytes(vec["hmac_tc2_msg"]), hashlib.sha384).digest())

    def t_tls_hkdf(m):
        prk = list(hmac.new(bytes(vec["hkdf_salt"]), bytes(vec["hkdf_ikm"]), hashlib.sha384).digest())
        okm = [0] * 64
        assert m.call("hkdf_expand_sha384", [prk, vec["hkdf_info"], okm])
        t1 = hmac.new(bytes(prk), bytes(vec["hkdf_info"]) + b"\x01", hashlib.sha384).digest()
        t2 = hmac.new(bytes(prk), t1 + bytes(vec["hkdf_info"]) + b"\x02", hashlib.sha384).digest()
        assert okm == list((t1 + t2)[:64])
        assert not m.call("hkdf_expand_sha384", [prk, vec["hkdf_info"], [0] * 12241])

    def t_tls_lbl(m):
        prk = [1] * 48
        out = [0] * 48
        assert m.call("tls13_hkdf_expand_label_sha384", [prk, list(b"derived"), [], out])
        info = (48).to_bytes(2, "big") + bytes([13]) + b"tls13 derived\x00\x01"
        assert out == list(hmac.new(bytes(prk), info, hashlib.sha384).digest())
        assert not m.call("tls13_hkdf_expand_label_sha384", [prk, [1] * 250, [], out])

    def t_kem_kg(m):
        ek = [0] * 1568
        dk = [0] * 3168
        m.call("ml_kem_1024_keygen_deterministic", [vec["kem_d"], vec["kem_z"], ek, dk])
        assert ek == vec["kem_ek"] and dk == vec["kem_dk"]

    def t_kem_enc(m):
        ct = [0] * 1568
        ss = [0] * 32
        assert m.call("ml_kem_1024_encaps_deterministic", [vec["kem_ek"], vec["kem_m"], ct, ss])
        assert ct == vec["kem_ct"] and ss == vec["kem_ss"]

    def t_kem_ek_chk(m):
        bad_ek = list(vec["kem_ek"])
        bad_ek[0] = 0x01
        bad_ek[1] = 0x0D
        assert not m.call("ml_kem_1024_check_ek", [bad_ek])

    def t_kem_compress_edge(m):
        assert m.call("ml_kem_compress", [832, 1]) == 0
        assert m.call("ml_kem_compress", [833, 1]) == 1
        assert m.call("ml_kem_compress", [2497, 1]) == 0
        assert m.call("ml_kem_compress", [3277, 5]) == 0

    def t_kem_bad_dk(m):
        bad_dk = list(vec["kem_dk"])
        bad_dk[3104] ^= 1
        ss = [0] * 32
        assert not m.call("ml_kem_1024_decaps", [bad_dk, vec["kem_ct"], ss])

    def t_kem_dec_rej(m):
        bad_ct = list(vec["kem_ct"])
        bad_ct[0] ^= 1
        ss = [0] * 32
        assert m.call("ml_kem_1024_decaps", [vec["kem_dk"], bad_ct, ss])
        assert ss == list(hashlib.shake_256(bytes(vec["kem_z"]) + bytes(bad_ct)).digest(32))

    def t_kem_dec_ok(m):
        ss = [0] * 32
        assert m.call("ml_kem_1024_decaps", [vec["kem_dk"], vec["kem_ct"], ss])
        assert ss == vec["kem_ss"]

    def t_loc_sha(m):
        assert m.call("sha384_bytes", [list(b"a" * 111)]) == list(hashlib.sha384(b"a" * 111).digest())
        assert m.call("sha384_bytes", [list(b"a" * 112)]) == list(hashlib.sha384(b"a" * 112).digest())
        assert m.call("sha512_bytes", [list(b"a" * 111)]) == list(hashlib.sha512(b"a" * 111).digest())
        assert m.call("sha512_bytes", [list(b"a" * 112)]) == list(hashlib.sha512(b"a" * 112).digest())

    def t_loc_fw(m):
        cb = list(m.consts["LOCAL_DEV_BUNDLE_MAGIC"].to_bytes(8, "little")) + list((0x7109871A).to_bytes(4, "little"))
        assert m.call("verify_local_mldsa87_bundle", [1, 1, cb]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "ClassicalCryptoForbidden", None))
        cb2 = list(m.consts["LOCAL_DEV_BUNDLE_MAGIC"].to_bytes(8, "little")) + list((0xF05368C0).to_bytes(4, "little"))
        assert m.call("verify_local_mldsa87_bundle", [1, 1, cb2]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "ClassicalCryptoForbidden", None))
        cb3 = list(m.consts["LOCAL_DEV_BUNDLE_MAGIC"].to_bytes(8, "little")) + list((0x42524544).to_bytes(4, "little"))
        assert m.call("verify_local_mldsa87_bundle", [1, 1, cb3]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "ClassicalCryptoForbidden", None))

    def t_loc_janus(m):
        j, off, sz, cd = build_apk_with_scheme(0x42525051, prefix=b"\x64\x65\x78\x0a035\x00")
        assert m.call("validate_apk_sig_block_adjacent_to_cd", [j, off, sz, cd]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "JanusPolyglotDetected", None))
        o, off2, sz2, cd2 = build_apk_with_scheme(0x42525051, prefix=b"\x64\x65\x79\x0a036\x00")
        assert m.call("validate_apk_sig_block_adjacent_to_cd", [o, off2, sz2, cd2]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "JanusPolyglotDetected", None))
        unk, uo, us, uc = build_apk_with_scheme(0x1B93AD61)
        assert m.call("validate_apk_sig_block_adjacent_to_cd", [unk, uo, us, uc]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "InvalidSchemeId", None))
        dup, do, ds, dc = build_apk_with_pairs([(0x42525051, b"AAAAAAAA"), (0x42525051, b"BBBBBBBB")])
        assert m.call("validate_apk_sig_block_adjacent_to_cd", [dup, do, ds, dc]) == StvVariant("Result", "Err", StvVariant("LocalSecError", "MalformedSigBlock", None))

    def t_loc_dsa_ok(m):
        assert m.call("ml_dsa_87_verify_strict", [vec["dsa_pk"], vec["dsa_msg"], vec["dsa_sig"]])

    def t_loc_dsa_bad_sig(m):
        bs = list(vec["dsa_sig"])
        bs[0] ^= 1
        assert not m.call("ml_dsa_87_verify_strict", [vec["dsa_pk"], vec["dsa_msg"], bs])

    def t_loc_ct48(m):
        a = [1] * 48
        b = [1] * 48
        b[47] = 2
        assert m.call("ct_digest_eq_48", [a, a])
        assert not m.call("ct_digest_eq_48", [a, b])

    def t_loc_hint(m):
        h1 = list(range(75)) + [75, 75, 75, 75, 75, 75, 75, 76]
        assert not m.call("ml_dsa_hint_bit_unpack", [h1, [0] * 2048])
        h2 = [0] * 83
        h2[0] = 3
        h2[1] = 3
        for i in range(75, 83):
            h2[i] = 2
        assert not m.call("ml_dsa_hint_bit_unpack", [h2, [0] * 2048])
        h3 = [0] * 83
        h3[5] = 9
        assert not m.call("ml_dsa_hint_bit_unpack", [h3, [0] * 2048])
        h4 = [0] * 83
        h4[0] = 0
        h4[1] = 1
        h4[75] = 2
        h4[76] = 1
        for i in range(77, 83):
            h4[i] = 2
        assert not m.call("ml_dsa_hint_bit_unpack", [h4, [0] * 2048])

    def t_loc_zbound(m):
        zb = list(vec["dsa_sig"])
        v0 = 524288 - 524168
        zb[64] = v0 & 0xFF
        zb[65] = (v0 >> 8) & 0xFF
        zb[66] = (zb[66] & 0xF0) | ((v0 >> 16) & 0x0F)
        assert not m.call("dsa_unpack_z_checked", [zb, 0, [0] * 256])
        zn = list(vec["dsa_sig"])
        vn = 524288 + 524168
        zn[64] = vn & 0xFF
        zn[65] = (vn >> 8) & 0xFF
        zn[66] = (zn[66] & 0xF0) | ((vn >> 16) & 0x0F)
        assert not m.call("dsa_unpack_z_checked", [zn, 0, [0] * 256])
        z1 = list(vec["dsa_sig"])
        z1[66] = (z1[66] & 0x0F) | ((v0 & 0x0F) << 4)
        z1[67] = (v0 >> 4) & 0xFF
        z1[68] = (v0 >> 12) & 0xFF
        assert not m.call("dsa_unpack_z_checked", [z1, 0, [0] * 256])

    def t_loc_use_hint(m):
        assert m.call("ml_dsa_use_hint", [1, 8380416]) == 15
        assert m.call("ml_dsa_use_hint", [0, 8380416]) == 0
        assert m.call("ml_dsa_use_hint", [1, 261888 * 2 + 1]) == 2
        assert m.call("ml_dsa_use_hint", [1, 261888 * 2]) == 0

    def t_ks_len_err(m):
        v = m.call("vault_new", [1])
        m.call("transition_lock_state", [v, m.consts["LOCK_STATE_UNLOCKED"], True])
        assert m.call("create_key_slot_with_alg", [v, m.consts["KEY_ALG_CNSA2_ML_DSA_87"], 1, m.consts["KEY_PURPOSE_SIGN"], False, 16, 1, 2, 3, 4]) == StvVariant("Result", "Err", StvVariant("KeyError", "WeakKey", None))
        assert m.call("create_key_slot_with_alg", [v, m.consts["KEY_ALG_CNSA2_ML_DSA_87"], 1, m.consts["KEY_PURPOSE_FBE_WRAP"], False, 32, 1, 2, 3, 4]) == StvVariant("Result", "Err", StvVariant("KeyError", "PurposeMismatch", None))
        cap = m.call("create_key_slot", [v, 1, 2, False, 11, 22, 33, 44]).value
        nb = [m.call("empty_aead_nonce_96", [])]
        tb = [[0] * 16]
        nr = StvRef(lambda: nb[0], lambda val: nb.__setitem__(0, val))
        tr = StvRef(lambda: tb[0], lambda val: tb.__setitem__(0, val))
        assert m.call("vault_seal_aead", [v, cap, [1], [1, 2], [0], nr, tr]) == StvVariant("Result", "Err", StvVariant("KeyError", "BufferLengthMismatch", None))

    def t_ks_r4(m):
        v = m.call("vault_new", [1])
        m.call("transition_lock_state", [v, m.consts["LOCK_STATE_UNLOCKED"], True])
        fbe_cap = m.call("create_key_slot", [v, 2, m.consts["KEY_PURPOSE_FBE_WRAP"], True, 11, 22, 33, 44]).value
        dek_pt = list(range(32, 64))
        dek_ct = [0] * 32
        nb = [m.call("empty_aead_nonce_96", [])]
        tb = [[0] * 16]
        nr = StvRef(lambda: nb[0], lambda val: nb.__setitem__(0, val))
        tr = StvRef(lambda: tb[0], lambda val: tb.__setitem__(0, val))
        assert m.call("seal_fbe_dek", [v, fbe_cap, True, [5], dek_pt, dek_ct, nr, tr]) == StvVariant("Result", "Ok", None)
        assert dek_ct != dek_pt
        assert m.call("seal_fbe_dek", [v, fbe_cap, False, [5], dek_pt, dek_ct, nr, tr]) == StvVariant("Result", "Err", StvVariant("KeyError", "FbeClassMismatch", None))
        assert m.call("mint_aead_nonce_96", [v, fbe_cap]) == StvVariant("Result", "Err", StvVariant("KeyError", "PurposeMismatch", None))
        assert m.call("revoke_key_slot", [v, fbe_cap.slot_idx]).tag == "Ok"
        assert v.slots[fbe_cap.slot_idx].key_w0 == 0
        m.call("emergency_wipe_vault", [v])
        assert v.lock_state == m.consts["LOCK_STATE_EMERGENCY_WIPED"]

    def t_tls_r4(m):
        assert m.consts["TLS_MAX_RECORD_SEQ"] <= (1 << 24)
        assert m.call("parse_tls_record_header", [[22, 0x03, 0x03, 0x40, 0x01] + [0] * 16385]) == StvVariant("Result", "Err", StvVariant("TlsError", "InvalidRecordLength", None))
        c = m.call("tls13_new_client", [])
        m.call("tls13_send_client_hello", [c])
        m.call("tls13_on_server_hello_cnsa2", [c, 0x0304, 0x1302, 0x0202, [1] * 32])
        m.call("tls13_on_encrypted_extensions", [c, True])
        m.call("tls13_on_certificate", [c, True, True])
        m.call("tls13_on_cert_verify_cnsa2", [c, 0x0906, True])
        assert m.call("tls13_on_server_finished", [c, True]).tag == "Ok"
        assert c.state == m.consts["TLS_STATE_WAIT_CLIENT_FINISHED"]
        c_bad = clone_val(c)
        c_bad.state = m.consts["TLS_STATE_CONNECTED"]
        assert m.call("tls13_on_rx_key_update", [c_bad]) == StvVariant("Result", "Err", StvVariant("TlsError", "InvalidState", None))
        assert m.call("tls13_send_client_finished", [c]).tag == "Ok"
        assert c.state == m.consts["TLS_STATE_CONNECTED"]
        assert m.call("tls13_on_close_notify", [c]).tag == "Ok"
        assert m.call("tls13_check_cnsa2_suite", [c, 0x1301, 0x0202, 0x0906]) == StvVariant("Result", "Err", StvVariant("TlsError", "Closed", None))
        assert c.state == m.consts["TLS_STATE_CLOSED"]

    def t_loc_hwm(m):
        reg = m.call("empty_app_registry", [])
        m.call("registry_init", [reg])
        perms = m.call("empty_perm_table", [])
        m.call("perm_table_init", [perms])
        pickers = m.call("empty_picker_table", [])
        m.call("picker_table_init", [pickers])
        bm = list(b"hwm-test")
        d1 = hashlib.sha384(b"BREDBND1" + (7).to_bytes(4, "little") + (1).to_bytes(8, "little") + len(bm).to_bytes(8, "little") + bytes(bm)).digest()
        pk1, sig1 = py_ml_dsa_87_keygen_sign(bytes(range(2, 34)), d1)
        b1 = list(m.consts["LOCAL_DEV_BUNDLE_MAGIC"].to_bytes(8, "little")) + list(m.consts["CNSA2_ML_DSA_87_SCHEME_ID"].to_bytes(4, "little")) + list(pk1) + list(sig1) + bm
        v1 = m.call("verify_local_mldsa87_bundle", [7, 1, b1]).value
        m.call("local_install_or_reinstall", [reg, perms, pickers, v1, True])
        g1 = m.call("lookup_installed_app", [reg, 7]).value.data_dir_gen
        m.call("local_uninstall_app", [reg, perms, pickers, 7])
        d2 = hashlib.sha384(b"BREDBND1" + (7).to_bytes(4, "little") + (2).to_bytes(8, "little") + len(bm).to_bytes(8, "little") + bytes(bm)).digest()
        pk2, sig2 = py_ml_dsa_87_keygen_sign(bytes(range(2, 34)), d2)
        b2 = list(m.consts["LOCAL_DEV_BUNDLE_MAGIC"].to_bytes(8, "little")) + list(m.consts["CNSA2_ML_DSA_87_SCHEME_ID"].to_bytes(4, "little")) + list(pk2) + list(sig2) + bm
        v2 = m.call("verify_local_mldsa87_bundle", [7, 2, b2]).value
        m.call("local_install_or_reinstall", [reg, perms, pickers, v2, True])
        assert m.call("lookup_installed_app", [reg, 7]).value.data_dir_gen > g1

    def t_kem_d_bounds(m):
        assert m.call("ml_kem_compress", [100, 0]) == 0
        assert m.call("ml_kem_compress", [100, 13]) == 0
        assert m.call("ml_kem_decompress", [100, 0]) == 0
        assert m.call("ml_kem_decompress", [100, 13]) == 0

    mutants = [
        ("ks_alg_allow_all", ks_src, "return alg_id == KEY_ALG_CNSA2_AES_256_GCM || alg_id == KEY_ALG_CNSA2_ML_DSA_87;", "return true;", t_ks_alg),
        ("ks_key_len_skip", ks_src, "if key.len() != AES256_KEY_LEN {", "if false {", t_ks_alg),
        ("ks_aes_rcon0", ks_src, "0x01u8, 0x02u8, 0x04u8,", "0x02u8, 0x02u8, 0x04u8,", t_aes_enc),
        ("ks_aes_gf_poly", ks_src, "0x1Bu8 & hi_mask", "0x1Du8 & hi_mask", t_aes_enc),
        ("ks_aes_sbox_c", ks_src, "^ 0x63u8;", "^ 0x62u8;", t_aes_enc),
        ("ks_aes_inv_sbox_c", ks_src, "^ 0x05u8;", "^ 0x04u8;", t_aes_dec),
        ("ks_aes_rounds_13", ks_src, "while r < AES256_ROUNDS {", "while r < 13usize {", t_aes_enc),
        ("ks_aes_rk_rem4", ks_src, "else if rem == 4usize {", "else if rem == 5usize {", t_aes_enc),
        ("ks_aes_shift_row", ks_src, "state[1usize] = state[5usize];", "state[1usize] = state[9usize];", t_aes_enc),
        ("ks_aes_inv_shift", ks_src, "state[5usize] = state[1usize];", "state[5usize] = state[9usize];", t_aes_dec),
        ("ks_aes_mixcol_2", ks_src, "gf256_mul(a0, 2u8) ^ gf256_mul(a1, 3u8)", "gf256_mul(a0, 3u8) ^ gf256_mul(a1, 2u8)", t_aes_enc),
        ("ks_aes_invmix_e", ks_src, "gf256_mul(a0, 0x0Eu8) ^ gf256_mul(a1, 0x0Bu8)", "gf256_mul(a0, 0x0Fu8) ^ gf256_mul(a1, 0x0Bu8)", t_aes_dec),
        ("ks_aes_no_final_rk", ks_src, "aes_add_round_key(&mut state, &rk, AES256_ROUNDS);", "aes_add_round_key(&mut state, &rk, 0usize);", t_aes_enc),
        ("ks_aes_dec_no_init_rk", ks_src, "aes_add_round_key(&mut state, &rk, AES256_ROUNDS);\n    let mut r: usize = AES256_ROUNDS - 1usize;", "let mut r: usize = AES256_ROUNDS - 1usize;", t_aes_dec),
        ("ks_gcm_r_hi", ks_src, "0xE100_0000_0000_0000u64;", "0xE000_0000_0000_0000u64;", t_gcm_seal),
        ("ks_gcm_j0_byte", ks_src, "j0[15usize] = 1u8;", "j0[15usize] = 2u8;", t_gcm_seal),
        ("ks_gcm_inc32_skip", ks_src, "v = v +% 1u32;", "v = v +% 2u32;", t_gcm_seal),
        ("ks_gcm_no_aad", ks_src, "ghash_absorb_slice(&mut acc, h, aad);", "let _ = aad;", t_gcm_aad),
        ("ks_gcm_no_lens", ks_src, "let x: [u64; 2] = [acc[0usize] ^ aad_bits, acc[1usize] ^ ct_bits];", "let x: [u64; 2] = [acc[0usize], acc[1usize]];", t_gcm_seal),
        ("ks_gcm_skip_tag", ks_src, "if !ct_tag_eq_16(&expected_tag, tag) {", "if false {", t_gcm_open_rej),
        ("ks_gcm_no_zeroize", ks_src, "zeroize_slice(pt_out);\n        barriers.compiler_fence();\n        return false;", "barriers.compiler_fence();\n        return false;", t_gcm_open_rej),
        ("ks_gcm_no_tag_mask", ks_src, "tag[i] = s[i] ^ mask[i];", "tag[i] = s[i];", t_gcm_seal),
        ("ks_ct_always_eq", ks_src, "diff = diff | (a[i] ^ b[i]);", "diff = diff | 0u8;", t_ks_ct),
        ("ks_ct_and", ks_src, "diff = diff | (a[i] ^ b[i]);", "diff = diff & (a[i] ^ b[i]);", t_ks_ct),

        ("tls_fw_cs", tls_src, "return cipher_suite == TLS_CIPHER_AES_256_GCM_SHA384;", "return true;", t_tls_fw),
        ("tls_fw_grp", tls_src, "return group_id == TLS_GROUP_ML_KEM_1024;", "return true;", t_tls_fw),
        ("tls_fw_sig", tls_src, "return sig_alg == TLS_SIG_ML_DSA_87;", "return true;", t_tls_fw),
        ("tls_fw_no_abort", tls_src, "tls13_abort(conn);\n        return Result.Err(TlsError.ClassicalCryptoForbidden);", "return Result.Err(TlsError.ClassicalCryptoForbidden);", t_tls_fw),
        ("tls_sha384_iv0", tls_src, "0xcbbb9d5dc1059ed8u64", "0xcbbb9d5dc1059ed9u64", t_tls_sha384),
        ("tls_sha384_rounds79", loc_src, "while t < 80usize {", "while t < 79usize {", t_loc_sha),
        ("tls_sha384_pad", tls_src, "if ctx.block_len > 112usize {", "if ctx.block_len >= 112usize {", t_tls_sha384),
        ("tls_hmac_ipad", tls_src, "0x36u8;", "0x37u8;", t_tls_hmac),
        ("tls_hmac_opad", tls_src, "0x5cu8;", "0x5du8;", t_tls_hmac),
        ("tls_hmac_no_longkey", tls_src, "if key.len() > SHA512_BLOCK_LEN {", "if false {", t_tls_hmac),
        ("tls_hkdf_max_off", tls_src, "if out.len() > HKDF_SHA384_MAX_OUTPUT_LEN {", "if false {", t_tls_hkdf),
        ("tls_hkdf_ctr0", tls_src, "let mut counter: u8 = 1u8;", "let mut counter: u8 = 0u8;", t_tls_hkdf),
        ("tls_hkdf_no_prev", tls_src, "prev_len = SHA384_DIGEST_LEN;", "prev_len = 0usize;", t_tls_hkdf),
        ("tls_lbl_space", tls_src, "info[8usize] = 0x20u8;", "info[8usize] = 0x21u8;", t_tls_lbl),
        ("tls_lbl_cap", tls_src, "if label.len() > 249usize {", "if false {", t_tls_lbl),
        ("tls_kem_keccak_rc0", tls_src, "0x0000000000000001u64, 0x0000000000008082u64,", "0x0000000000000003u64, 0x0000000000008082u64,", t_kem_kg),
        ("tls_kem_keccak_r23", tls_src, "while round < 24usize {", "while round < 23usize {", t_kem_kg),
        ("tls_kem_sha3_dom", tls_src, "kem_sponge_finalize(&mut s, 0x06u8);", "kem_sponge_finalize(&mut s, 0x07u8);", t_kem_kg),
        ("tls_kem_shake_dom", tls_src, "kem_sponge_finalize(&mut s, 0x1Fu8);", "kem_sponge_finalize(&mut s, 0x1Eu8);", t_kem_dec_rej),
        ("tls_kem_zeta1", tls_src, "1i32, 1729i32, 2580i32,", "1i32, 1728i32, 2580i32,", t_kem_kg),
        ("tls_kem_inv128", tls_src, "3303i32;", "3302i32;", t_kem_enc),
        ("tls_kem_compress_half", tls_src, "+ 1664i64;", "+ 1663i64;", t_kem_compress_edge),
        ("tls_kem_ek_chk_off", tls_src, "if c0 >= ML_KEM_1024_Q || c1 >= ML_KEM_1024_Q {", "if false {", t_kem_ek_chk),
        ("tls_kem_fo_no_rej", tls_src, "ss_out[si] = (k_prime[si] & eq_mask) | (k_bar[si] & neq_mask);", "ss_out[si] = k_prime[si];", t_kem_dec_rej),
        ("tls_kem_fo_always_rej", tls_src, "let eq_mask: u8 = ((nz -% 1u32) & 0xFFu32) as% u8;", "let eq_mask: u8 = 0u8;", t_kem_dec_ok),
        ("tls_kem_h_ek_skip", tls_src, "if !kem_ct_eq_32(&h_calc, &h_stored) {", "if false {", t_kem_bad_dk),
        ("tls_kem_ntt_sub", tls_src, "f[j + len] = kem_sub_mod_q(fj, t);", "f[j + len] = kem_add_mod_q(fj, t);", t_kem_kg),
        ("tls_kem_gamma_sign", tls_src, "if (i & 1usize) == 0usize then z else (ML_KEM_1024_Q - z)", "z", t_kem_kg),

        ("loc_sha384_iv0", loc_src, "0xcbbb9d5dc1059ed8u64", "0xcbbb9d5dc1059ed9u64", t_loc_sha),
        ("loc_sha512_iv0", loc_src, "0x6a09e667f3bcc908u64", "0x6a09e667f3bcc909u64", t_loc_sha),
        ("loc_sha512_rounds", loc_src, "while t < 80usize {", "while t < 79usize {", t_loc_sha),
        ("loc_sha512_pad", loc_src, "if ctx.block_len > 112usize {", "if ctx.block_len >= 112usize {", t_loc_sha),
        ("loc_fw_scheme_a", loc_src, "0x7109_871Au32;", "0x7109_871Bu32;", t_loc_fw),
        ("loc_fw_scheme_b", loc_src, "0xF053_68C0u32;", "0xF053_68C1u32;", t_loc_fw),
        ("loc_fw_scheme_c", loc_src, "0x4252_4544u32;", "0x4252_4545u32;", t_loc_fw),
        ("loc_janus_byte0", loc_src, "buf[0usize] != 0x50u8", "buf[0usize] != 0x64u8", t_loc_janus),
        ("loc_janus_byte3", loc_src, "buf[3usize] != 0x04u8", "buf[3usize] != 0x0Au8", t_loc_janus),
        ("loc_unknown_scheme_allow", loc_src, "if pair_id != CNSA2_ML_DSA_87_SCHEME_ID {", "if false {", t_loc_janus),
        ("loc_dup_scheme_allow", loc_src, "if found_cnsa2 {\n            return Result.Err(LocalSecError.MalformedSigBlock);", "if false {\n            return Result.Err(LocalSecError.MalformedSigBlock);", t_loc_janus),
        ("loc_dsa_hint_omega", loc_src, "if end < index || end > ML_DSA_87_OMEGA {", "if end < index {", t_loc_hint),
        ("loc_dsa_hint_end_dec", loc_src, "if end < index || end > ML_DSA_87_OMEGA {", "if end > ML_DSA_87_OMEGA {", t_loc_hint),
        ("loc_dsa_hint_inc", loc_src, "if prev >= pos {", "if prev > pos {", t_loc_hint),
        ("loc_dsa_hint_pad", loc_src, "if y[pad] != 0u8 {", "if false {", t_loc_hint),
        ("loc_dsa_z_bound", loc_src, "if z0 <= -ML_DSA_87_Z_BOUND || z0 >= ML_DSA_87_Z_BOUND {", "if false {", t_loc_zbound),
        ("loc_dsa_z_neg_bound", loc_src, "if z0 <= -ML_DSA_87_Z_BOUND || z0 >= ML_DSA_87_Z_BOUND {", "if z0 >= ML_DSA_87_Z_BOUND {", t_loc_zbound),
        ("loc_dsa_z1_bound", loc_src, "if z1 <= -ML_DSA_87_Z_BOUND || z1 >= ML_DSA_87_Z_BOUND {", "if false {", t_loc_zbound),
        ("loc_dsa_use_hint_r0_le0", loc_src, "return (r1 + 15i64) & 15i64;", "return (r1 + 1i64) & 15i64;", t_loc_use_hint),
        ("loc_dsa_use_hint_qm1", loc_src, "if r - r0 == ML_DSA_87_Q - 1i64 {\n        return 0i64;", "if false {\n        return 0i64;", t_loc_use_hint),
        ("ks_mldsa87_key_len_skip", ks_src, "if alg_id == KEY_ALG_CNSA2_ML_DSA_87 && key_len != AES256_KEY_LEN {", "if false {", t_ks_len_err),
        ("ks_vault_len_mismatch_err", ks_src, "if ct_out.len() != pt.len()\n        || (pt.len() as u64) > AES256_GCM_MAX_PT_LEN\n        || (aad.len() as u64) > AES256_GCM_MAX_AAD_LEN {\n        return Result.Err(KeyError.BufferLengthMismatch);", "if ct_out.len() != pt.len()\n        || (pt.len() as u64) > AES256_GCM_MAX_PT_LEN\n        || (aad.len() as u64) > AES256_GCM_MAX_AAD_LEN {\n        return Result.Err(KeyError.NonceExhausted);", t_ks_len_err),
        ("tls_kem_d_bounds_skip", tls_src, "if d == 0u32 || d > 12u32 {\n        return 0i32;\n    }\n    let xn: i32 = kem_mod_q(x);", "let xn: i32 = kem_mod_q(x);", t_kem_d_bounds),
        ("tls_kem_barrett_const", tls_src, "let mut q_est: i64 = (num * 20159i64) >> 26i64;", "let mut q_est: i64 = (num * 20158i64) >> 26i64;", t_kem_compress_edge),
        ("loc_dsa_ct_eq_skip", loc_src, "return ct_digest_eq_64(&c_tilde, &c_tilde_prime);", "return true;", t_loc_dsa_bad_sig),
        ("loc_ct48_and", loc_src, "while i < SIGNER_DIGEST_SHA384_LEN {\n        diff = diff | (a[i] ^ b[i]);", "while i < SIGNER_DIGEST_SHA384_LEN {\n        diff = diff & (a[i] ^ b[i]);", t_loc_ct48),
        ("loc_dsa_ct_eq_and", loc_src, "while i < ML_DSA_87_C_TILDE_LEN {\n        diff = diff | (a[i] ^ b[i]);", "while i < ML_DSA_87_C_TILDE_LEN {\n        diff = diff & (a[i] ^ b[i]);", t_loc_dsa_bad_sig),
        ("loc_dsa_keccak_r23", loc_src, "while round < 24usize {", "while round < 23usize {", t_loc_dsa_ok),
        ("loc_dsa_zeta1", loc_src, "1i64, 4808194i64, 3765607i64,", "1i64, 4808193i64, 3765607i64,", t_loc_dsa_ok),
        ("loc_dsa_inv256", loc_src, "8347681i64;", "8347680i64;", t_loc_dsa_ok),
        ("loc_dsa_t1_shift", loc_src, "t1_poly[tp] = t1_poly[tp] << 13i64;", "t1_poly[tp] = t1_poly[tp] << 12i64;", t_loc_dsa_ok),
        ("loc_dsa_use_hint_dir", loc_src, "return (r1 + 1i64) & 15i64;", "return (r1 + 15i64) & 15i64;", t_loc_dsa_ok),
        ("ks_alg_purpose_sep", ks_src, "if !is_valid_alg_purpose(alg_id, allowed_purpose) {", "if false {", t_ks_len_err),
        ("ks_fbe_class_check", ks_src, "if is_ce != slot_is_ce {", "if false {", t_ks_r4),
        ("ks_wipe_state_skip", ks_src, "vault.lock_state = LOCK_STATE_EMERGENCY_WIPED;", "vault.lock_state = LOCK_STATE_LOCKED;", t_ks_r4),
        ("tls_max_pt_skip", tls_src, "let max_len: usize = if content_type == TLS_CONTENT_APPLICATION_DATA then TLS_MAX_CIPHERTEXT else TLS_MAX_PLAINTEXT;", "let max_len: usize = TLS_MAX_CIPHERTEXT;", t_tls_r4),
        ("tls_wait_cf_skip", tls_src, "conn.state = TLS_STATE_WAIT_CLIENT_FINISHED;", "conn.state = TLS_STATE_CONNECTED;", t_tls_r4),
        ("tls_rx_ku_cf_skip", tls_src, "pub fn tls13_on_rx_key_update(conn: &mut Tls13Conn) -> Result<u32, TlsError> {\n    if conn.state == TLS_STATE_ABORTED {\n        return Result.Err(TlsError.Aborted);\n    }\n    if conn.state == TLS_STATE_CLOSED {\n        return Result.Err(TlsError.Closed);\n    }\n    if conn.state != TLS_STATE_CONNECTED || !all_handshake_flags_ok(&*conn) || !conn.client_finished_sent {", "pub fn tls13_on_rx_key_update(conn: &mut Tls13Conn) -> Result<u32, TlsError> {\n    if conn.state == TLS_STATE_ABORTED {\n        return Result.Err(TlsError.Aborted);\n    }\n    if conn.state == TLS_STATE_CLOSED {\n        return Result.Err(TlsError.Closed);\n    }\n    if conn.state != TLS_STATE_CONNECTED || !all_handshake_flags_ok(&*conn) {", t_tls_r4),
        ("tls_closed_abort_skip", tls_src, "if conn.state == TLS_STATE_CLOSED {\n        return Result.Err(TlsError.Closed);\n    }\n    if !is_allowed_cnsa2_cipher_suite(cipher_suite)", "if !is_allowed_cnsa2_cipher_suite(cipher_suite)", t_tls_r4),
        ("loc_hwm_uninstall_reset", loc_src, "match find_hwm_slot(reg, pkg.app_id) {", "match Option.None {", t_loc_hwm),
    ]

    killed = 0
    survived = []
    for name, src, old, new, tfn in mutants:
        if check_mut(src, old, new, tfn):
            killed += 1
        else:
            survived.append(name)
    assert not survived, f"Surviving mutants ({len(survived)}/{len(mutants)}): {survived}"
    return killed, len(mutants)


def main():
    skip_lean = (DASHDASH + "skip-lean-check") in sys.argv[1:]
    check_no_comments_and_lint()
    check_no_forbidden_classical_tokens()
    ks = make_interpreter(read_text(KEYSTORE_STV))
    loc = make_interpreter(read_text(LOCAL_STV))
    tls = make_interpreter(read_text(TLS13_STV), imports={"keystore_crypto": ks, "local_pkg_perm": loc})
    if not skip_lean:
        check_lean_parity(ks, tls, loc)
    check_constant_time_discipline()
    vec = make_test_vectors()
    run_all_vectors(ks, tls, loc, vec)
    killed, total = run_mutants(vec)
    lean_status = "SKIPPED" if skip_lean else "OK"
    print(f"verify_security_crypto_mutants: PASS (lean_parity={lean_status}, forbidden_classical=0, ct_audit=OK, fips_vectors=OK, mutants={killed}/{total} killed)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
