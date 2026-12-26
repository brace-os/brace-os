import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TRAP_FRAME_STV = ROOT / "kernel" / "hal" / "src" / "trap_frame.stv"
SYSREG_STV = ROOT / "kernel" / "hal" / "src" / "sysreg.stv"
HW_STATE_STV = ROOT / "kernel" / "hal" / "src" / "hw_state.stv"
SLAB_STV = ROOT / "kernel" / "core" / "src" / "slab.stv"
VMSA_STV = ROOT / "kernel" / "core" / "src" / "vmsa.stv"
SCHED_STV = ROOT / "kernel" / "core" / "src" / "sched.stv"
TRAP_DISPATCH_STV = ROOT / "kernel" / "core" / "src" / "trap_dispatch.stv"
ENTRY_STV = ROOT / "kernel" / "core" / "src" / "entry.stv"
CAP_STV = ROOT / "kernel" / "core" / "src" / "cap.stv"
BROKER_STV = ROOT / "kernel" / "core" / "src" / "broker.stv"
GICV3_STV = ROOT / "kernel" / "hal" / "src" / "gicv3.stv"
VECTORS_S = ROOT / "boot" / "vectors.S"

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


def u8(x):
    return int(x) & MASK8


def u16(x):
    return int(x) & MASK16


def u32(x):
    return int(x) & MASK32


def u64(x):
    return int(x) & MASK64


def usize(x):
    return int(x) & MASK64


def i32(x):
    v = int(x) & MASK32
    return v - 0x100000000 if v >= 0x80000000 else v


def i64(x):
    v = int(x) & MASK64
    return v - 0x10000000000000000 if v >= 0x8000000000000000 else v


def isize(x):
    return i64(x)


def cast_val(x, ty):
    if ty == "u8":
        return u8(x)
    if ty == "u16":
        return u16(x)
    if ty == "u32":
        return u32(x)
    if ty == "u64" or ty == "usize":
        return u64(x)
    if ty == "i32":
        return i32(x)
    if ty == "i64" or ty == "isize":
        return i64(x)
    return int(x)


def stv_div(a, b):
    if (a < 0) ^ (b < 0):
        return -divmod(-a, -b if b < 0 else b)[0] if a < 0 else -divmod(a, -b)[0]
    return divmod(a, b)[0]


def stv_mod(a, b):
    return a - stv_div(a, b) * b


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
    return v


TOKEN_SPEC = [
    ("WS", r"[ \t\r\n]+"),
    ("STR", r'"(?:\\.|[^"\\])*"'),
    ("HEX", r"0x[0-9a-fA-F_]+(?:u8|u16|u32|u64|usize|i8|i16|i32|i64|isize)?"),
    ("INT", r"[0-9][0-9_]*(?:u8|u16|u32|u64|usize|i8|i16|i32|i64|isize)?"),
    ("OP3", r"::<|as%|<<|>>|==|!=|<=|>=|&&|\|\||=>|->|\.\.|\+%|-%|\*%|\.\{"),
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
        if self.match("&"):
            parts.append("&")
            if self.match("mut"):
                parts.append("mut ")
        elif self.match("*"):
            parts.append("*")
            if self.match("mut") or self.match("const"):
                parts.append(self.toks[self.i - 1][1] + " ")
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
        while self.match("."):
            parts.append(".")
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

    def _skip_generic_params(self):
        if self.match("<"):
            depth = 1
            while depth > 0:
                t = self.next()[1]
                if t == "<":
                    depth += 1
                elif t == ">":
                    depth -= 1

    def parse_module(self):
        consts = {}
        fns = {}
        structs = {}
        enums = []
        methods = {}
        while self.peek()[0] != "EOF":
            kw0 = self.peek()[1]
            if kw0 in ("import", "allocator"):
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
                self._skip_generic_params()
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
            elif kw == "enum":
                self.next()
                ename = self.next()[1]
                enums.append(ename)
                self.expect("{")
                depth = 1
                while depth > 0:
                    t = self.next()[1]
                    if t == "{":
                        depth += 1
                    elif t == "}":
                        depth -= 1
            elif kw == "impl":
                self.next()
                first_name = self.next()[1]
                if self.match("for"):
                    _target_name = self.next()[1]
                    self.expect("{")
                    depth = 1
                    while depth > 0:
                        t = self.next()[1]
                        if t == "{":
                            depth += 1
                        elif t == "}":
                            depth -= 1
                    continue
                self.expect("{")
                impl_fns = methods.setdefault(first_name, {})
                while not self.match("}"):
                    mpub = self.match("pub")
                    if self.peek()[1] == "unsafe":
                        self.next()
                        if self.peek()[1] == "(":
                            d = 0
                            while True:
                                t = self.next()[1]
                                if t == "(":
                                    d += 1
                                elif t == ")":
                                    d -= 1
                                    if d == 0:
                                        break
                    self.expect("fn")
                    mname = self.next()[1]
                    self._skip_generic_params()
                    self.expect("(")
                    params = []
                    while not self.match(")"):
                        if self.peek()[1] == "&":
                            self.next()
                            self.match("mut")
                            self.expect("self")
                            params.append(("self", "&" + first_name))
                        elif self.peek()[1] == "self":
                            self.next()
                            params.append(("self", first_name))
                        else:
                            pname = self.next()[1]
                            self.expect(":")
                            pty = self.parse_type()
                            params.append((pname, pty))
                        self.match(",")
                    ret_ty = "()"
                    if self.match("->"):
                        ret_ty = self.parse_type()
                    body = self.parse_block()
                    impl_fns[mname] = (params, ret_ty, body, mpub)
            elif kw == "extern":
                self.next()
                if self.peek()[0] == "STR":
                    self.next()
                if self.peek()[1] == "fn":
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
                    fns[name] = (params, ret_ty, body, True)
                else:
                    self.expect("{")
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
                const_params = []
                if self.match("<"):
                    while not self.match(">"):
                        if self.match("const"):
                            cp = self.next()[1]
                            self.expect(":")
                            _cty = self.parse_type()
                            const_params.append(cp)
                        else:
                            self.next()
                            if self.match(":"):
                                self.parse_type()
                        self.match(",")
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
                fns[name] = (params, ret_ty, body, pub, const_params)
            else:
                self.next()
        return consts, fns, structs, enums, methods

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
                if self.match("("):
                    binds = [self.next()[1]]
                    while self.match(","):
                        binds.append(self.next()[1])
                    self.expect(")")
                    bind = tuple(binds)
                    is_mut_bind = False
                else:
                    is_mut_bind = self.match("mut")
                    bind = self.next()[1]
                self.expect(")")
                self.expect("=")
                expr = self.parse_expr()
                self.expect("else")
                else_blk = self.parse_block()
                self.expect(";")
                return ("let_else", pat_enum, pat_var, bind, expr, else_blk, is_mut_bind)
            if self.match("("):
                names = [self.next()[1]]
                while self.match(","):
                    names.append(self.next()[1])
                self.expect(")")
                self.expect("=")
                expr = self.parse_expr()
                self.expect(";")
                return ("let_tuple", names, expr)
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
        if kw == "loop":
            self.next()
            body = self.parse_block()
            return ("while", ("bool", True), body)
        if kw == "break":
            self.next()
            self.expect(";")
            return ("break",)
        if kw == "continue":
            self.next()
            self.expect(";")
            return ("continue",)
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
        parts = [t]
        while self.match("."):
            parts.append(self.next()[1])
        if len(parts) >= 2:
            bind = None
            if self.match("("):
                self.match("mut")
                bind = self.next()[1]
                self.expect(")")
            return ("variant", parts[-2], parts[-1], bind)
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
        if self.peek()[1] == "match":
            self.next()
            scrut = self.parse_or()
            self.expect("{")
            arms = []
            while not self.match("}"):
                pat = self.parse_pat()
                self.expect("=>")
                e = self.parse_expr()
                self.match(",")
                arms.append((pat, e))
            return ("match_expr", scrut, arms)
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
        if self.match("unsafe"):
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
            return self.parse_unary()
        return self.parse_postfix()

    def parse_postfix(self):
        e = self.parse_primary()
        while True:
            if self.match("::<"):
                gargs = []
                while not self.match(">"):
                    if self.match("{"):
                        gargs.append(self.parse_expr())
                        self.expect("}")
                    else:
                        gargs.append(self.parse_type())
                    self.match(",")
                e = ("generic", e, gargs)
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
                if self.match(".{"):
                    fields = []
                    while not self.match("}"):
                        fname = self.next()[1]
                        self.expect(":")
                        fexpr = self.parse_expr()
                        fields.append((fname, fexpr))
                        self.match(",")
                    e = ("struct", field, fields)
                else:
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
            if self.match(","):
                items = [e, self.parse_expr()]
                while self.match(","):
                    if self.peek()[1] == ")":
                        break
                    items.append(self.parse_expr())
                self.expect(")")
                return ("tuple", items)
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


class FakeHwState:
    def __init__(self):
        self.mem = {}
        self.flat_objs = {}
        self.sysregs = {
            ((3 << 14) | (0 << 11) | (0 << 7) | (7 << 3) | 0): (2 << 4),
            ((3 << 14) | (0 << 11) | (0 << 7) | (7 << 3) | 1): (1 << 20),
            ((3 << 14) | (0 << 11) | (1 << 7) | (0 << 3) | 2): (3 << 20),
            ((3 << 14) | (3 << 11) | (4 << 7) | (4 << 3) | 0): 0,
            ((3 << 14) | (3 << 11) | (4 << 7) | (4 << 3) | 1): 0,
        }
        self.tlbi_vae1is_calls = []
        self.tlbi_aside1is_calls = []
        self.tlbi_vmalle1is_calls = 0
        self.switch_calls = []
        self.eret_calls = 0
        self.per_core_addr = 0
        self.clrbhb_calls = 0
        self.fp_sve_cleared = 0
        self.dmb_ishst_calls = 0
        self.dmb_ishld_calls = 0
        self.wfi_calls = 0
        self.gic_acks = []
        self.gic_eois = []
        self.gic_dirs = []
        self.gic_masked_spis = []
        self.pending_irq_intids = []
        self.fail_mask_spi = False

    def reset(self):
        self.mem.clear()
        self.flat_objs.clear()
        self.sysregs.clear()
        self.sysregs[(3 << 14) | (0 << 11) | (0 << 7) | (7 << 3) | 0] = 2 << 4
        self.sysregs[(3 << 14) | (0 << 11) | (0 << 7) | (7 << 3) | 1] = 1 << 20
        self.sysregs[(3 << 14) | (0 << 11) | (1 << 7) | (0 << 3) | 2] = 3 << 20
        self.sysregs[(3 << 14) | (3 << 11) | (4 << 7) | (4 << 3) | 0] = 0
        self.sysregs[(3 << 14) | (3 << 11) | (4 << 7) | (4 << 3) | 1] = 0
        self.tlbi_vae1is_calls.clear()
        self.tlbi_aside1is_calls.clear()
        self.tlbi_vmalle1is_calls = 0
        self.switch_calls.clear()
        self.eret_calls = 0
        self.per_core_addr = 0
        self.clrbhb_calls = 0
        self.fp_sve_cleared = 0
        self.dmb_ishst_calls = 0
        self.dmb_ishld_calls = 0
        self.wfi_calls = 0
        self.gic_acks.clear()
        self.gic_eois.clear()
        self.gic_dirs.clear()
        self.gic_masked_spis.clear()
        self.pending_irq_intids.clear()
        self.fail_mask_spi = False

    def write_u64(self, addr, val):
        self.mem[u64(addr)] = u64(val)

    def read_u64(self, addr):
        return self.mem.get(u64(addr), 0)

    def scrub_raw_range_checked(self, base, start_off, end_off):
        if base == 0 or start_off > end_off:
            return False
        cur = start_off
        while end_off - cur >= 8:
            self.mem[u64(base + cur)] = 0
            cur += 8
        while cur < end_off:
            self.mem[u64(base + cur)] = 0
            cur += 1
        return True

    def slab_read_u64_checked(self, addr):
        if addr == 0 or (addr & 7) != 0:
            return getattr(StvEnum("Option"), "None")
        return StvEnum("Option").Some(self.mem.get(u64(addr), 0))

    def slab_write_u64_checked(self, addr, val):
        if addr == 0 or (addr & 7) != 0:
            return False
        self.mem[u64(addr)] = u64(val)
        return True

    def slab_read_u32_checked(self, addr):
        if addr == 0 or (addr & 3) != 0:
            return getattr(StvEnum("Option"), "None")
        return StvEnum("Option").Some(u32(self.mem.get(u64(addr), 0)))

    def slab_write_u32_checked(self, addr, val):
        if addr == 0 or (addr & 3) != 0:
            return False
        self.mem[u64(addr)] = u32(val)
        return True

    def bbm_clear_pte_addr(self, pte_addr):
        if pte_addr == 0 or (pte_addr & 7) != 0:
            return False
        self.mem[u64(pte_addr)] = 0
        return True

    def bbm_install_pte_addr(self, pte_addr, desc):
        if pte_addr == 0 or (pte_addr & 7) != 0 or (desc & 1) == 0:
            return False
        self.mem[u64(pte_addr)] = u64(desc)
        return True

    def tlbi_vae1is_leaf(self, asid, va):
        self.tlbi_vae1is_calls.append((u16(asid), u64(va)))

    def tlbi_vmalle1is_all(self):
        self.tlbi_vmalle1is_calls += 1

    def tlbi_aside1is_single(self, asid):
        self.tlbi_aside1is_calls.append(u16(asid))

    def switch_el0_tls_and_ttbr0(self, tpidr, tpidrro, ttbr0_pa, asid):
        if u16(asid) == 0 or ttbr0_pa == 0 or (ttbr0_pa & 0xFFF) != 0:
            return False
        if (ttbr0_pa & (~0x0000_FFFF_FFFF_F000)) != 0:
            return False
        tpidr_el0_reg = (3 << 14) | (3 << 11) | (13 << 7) | (0 << 3) | 2
        tpidrro_el0_reg = (3 << 14) | (3 << 11) | (13 << 7) | (0 << 3) | 3
        ttbr0_el1_reg = (3 << 14) | (0 << 11) | (2 << 7) | (0 << 3) | 0
        self.sysregs[tpidr_el0_reg] = u64(tpidr)
        self.sysregs[tpidrro_el0_reg] = u64(tpidrro)
        self.sysregs[ttbr0_el1_reg] = u64((ttbr0_pa & 0x0000_FFFF_FFFF_F000) | (u64(asid) << 48))
        self.switch_calls.append((u64(tpidr), u64(tpidrro), u64(ttbr0_pa), u16(asid)))
        return True

    def clear_fp_sve_cross_domain(self):
        cpacr_reg = (3 << 14) | (0 << 11) | (1 << 7) | (0 << 3) | 2
        cur = self.sysregs.get(cpacr_reg, 0)
        self.sysregs[cpacr_reg] = cur & (~((3 << 20) | (3 << 16)))
        self.fp_sve_cleared += 1
        return True

    def unbind_per_core_addr(self):
        self.per_core_addr = 0
        self.sysregs[(3 << 14) | (0 << 11) | (13 << 7) | (0 << 3) | 4] = 0
        return True

    def enforce_sctlr_wxn_pan(self):
        return None

    def sync_icache_pou_range(self, _va, _len):
        return True

    def bind_per_core_addr(self, addr):
        if addr == 0 or (addr & 7) != 0:
            return False
        self.per_core_addr = u64(addr)
        self.sysregs[(3 << 14) | (0 << 11) | (13 << 7) | (0 << 3) | 4] = u64(addr)
        return True

    def read_per_core_addr(self):
        return self.per_core_addr

    def irq_save_disable(self):
        return 0

    def irq_restore_checked(self, _prev):
        return None


class CompiledStvMod:
    def __init__(self, src, mod_name, shared_env, hw):
        self.mod_name = mod_name
        self.hw = hw
        toks = tokenize(src)
        self.const_defs, self.fns, self.structs, enum_names, self.methods = Parser(toks).parse_module()
        self.enums = {
            "Option": StvEnum("Option"),
            "Result": StvEnum("Result"),
        }
        for en in enum_names:
            self.enums[en] = StvEnum(en)
        self.ns = {
            "u8": u8, "u16": u16, "u32": u32, "u64": u64, "usize": usize,
            "i32": i32, "i64": i64, "isize": isize,
            "stv_div": stv_div, "stv_mod": stv_mod,
            "cast_val": cast_val, "clone_val": clone_val,
            "size_of": lambda: 64,
            "StvRef": StvRef, "StvStruct": StvStruct, "StvVariant": StvVariant,
            "_stv_set_ref": self._set_ref,
            "_stv_set_idx": self._set_idx,
            "_stv_set_fld": self._set_fld,
            "_stv_get_fld": self._get_fld,
            "_stv_call_method": self._call_method,
            "_stv_get_ref": self._get_ref,
            "_stv_res": self._res,
            "_stv_mkref_idx": self._mkref_idx,
            "_stv_mkref_fld": self._mkref_fld,
            "_stv_match_var": self._match_var,
            "_stv_hw": hw,
            "intrinsics": self._build_intrinsics(),
        }
        self.ns.update(shared_env)
        self.ns.update(self.enums)
        self.consts = {}
        self.fn_ret_tys = {}
        for n, finfo in self.fns.items():
            self.fn_ret_tys[n] = finfo[1]
        self.const_tys = {n: t for n, (t, _e) in self.const_defs.items()}
        lines = []
        for cname, (_cty, cexpr) in self.const_defs.items():
            lines.append(f"{cname} = {self._emit_expr(cexpr, {})}")
        for fname, finfo in self.fns.items():
            params, _ret_ty, body = finfo[0], finfo[1], finfo[2]
            cparams = finfo[4] if len(finfo) > 4 else []
            lines.extend(self._emit_fn(fname, params, body, cparams))
        for sname, mfns in self.methods.items():
            lines.append(f"class {sname}:")
            if not mfns:
                lines.append("    pass")
            for mname, (mparams, _mret, mbody, _mpub) in mfns.items():
                is_static = not (mparams and mparams[0][0] == "self")
                if is_static:
                    lines.append("    @staticmethod")
                lines.extend(self._emit_fn(mname, mparams, mbody, [], indent=1, method_struct=sname if not is_static else None))
        code = "\n".join(lines)
        exec(compile(code, f"<{mod_name}>", "exec"), self.ns)
        if mod_name == "trap_frame":
            def _est_type_bytes(val):
                if isinstance(val, StvStruct):
                    t = val.get("__type__")
                    if t == "TrapKernelState":
                        return 34500
                    if t == "McsScheduler":
                        return 11520
                    if t == "CSpace":
                        return 2568
                    if t == "BraceBroker":
                        return 3360
                    if t == "SchedContext":
                        return 368
                    if t == "TrapRuntimeHdr":
                        return 896
                    if t == "FpSimdBank":
                        return 544
                    if t == "CapEntry":
                        return 40
                    if t == "FutexWaiter":
                        return 32
                    if t == "ExitNotice":
                        return 16
                    return 64
                return 64

            def _py_load_kernel_flat(kernel_va, init):
                total = _est_type_bytes(init)
                if total == 0 or total > self.ns["MAX_KERNEL_FLAT_ELEM_BYTES"]:
                    return getattr(StvEnum("Option"), "None")
                if kernel_va == 0 or (kernel_va & 7) != 0 or kernel_va < self.ns["TRAP_KERNEL_VA_MIN"]:
                    return getattr(StvEnum("Option"), "None")
                obj = hw.flat_objs.get(u64(kernel_va))
                if obj is None:
                    return getattr(StvEnum("Option"), "None")
                return StvEnum("Option").Some(clone_val(obj))

            def _py_store_kernel_flat(kernel_va, val):
                real_val = CompiledStvMod._res(val)
                total = _est_type_bytes(real_val)
                if total == 0 or total > self.ns["MAX_KERNEL_FLAT_ELEM_BYTES"]:
                    return False
                if kernel_va == 0 or (kernel_va & 7) != 0 or kernel_va < self.ns["TRAP_KERNEL_VA_MIN"]:
                    return False
                hw.flat_objs[u64(kernel_va)] = clone_val(real_val)
                return True

            def _py_load_kernel_flat_elem(base_va, idx, init):
                eb = _est_type_bytes(init)
                if eb == 0 or eb > self.ns["MAX_KERNEL_FLAT_ELEM_BYTES"]:
                    return getattr(StvEnum("Option"), "None")
                if base_va == 0 or (base_va & 7) != 0 or base_va < self.ns["TRAP_KERNEL_VA_MIN"]:
                    return getattr(StvEnum("Option"), "None")
                return _py_load_kernel_flat(base_va + (idx * eb), init)

            def _py_store_kernel_flat_elem(base_va, idx, val):
                real_val = CompiledStvMod._res(val)
                eb = _est_type_bytes(real_val)
                if eb == 0 or eb > self.ns["MAX_KERNEL_FLAT_ELEM_BYTES"]:
                    return False
                if base_va == 0 or (base_va & 7) != 0 or base_va < self.ns["TRAP_KERNEL_VA_MIN"]:
                    return False
                return _py_store_kernel_flat(base_va + (idx * eb), real_val)

            self.ns["load_kernel_flat"] = _py_load_kernel_flat
            self.ns["store_kernel_flat"] = _py_store_kernel_flat
            self.ns["load_kernel_flat_elem"] = _py_load_kernel_flat_elem
            self.ns["store_kernel_flat_elem"] = _py_store_kernel_flat_elem
        for cname in self.const_defs:
            self.consts[cname] = self.ns[cname]

    def _build_intrinsics(self):
        hw = self.hw

        class Intrinsics:
            @staticmethod
            def raw_read_once_u64(addr):
                return hw.mem.get(u64(addr), 0)

            @staticmethod
            def raw_write_once_u64(addr, val):
                hw.mem[u64(addr)] = u64(val)

            @staticmethod
            def raw_read_once_u32(addr):
                return u32(hw.mem.get(u64(addr), 0))

            @staticmethod
            def raw_write_once_u32(addr, val):
                hw.mem[u64(addr)] = u32(val)

            @staticmethod
            def raw_read_once_u16(addr):
                return u16(hw.mem.get(u64(addr), 0))

            @staticmethod
            def raw_write_once_u16(addr, val):
                hw.mem[u64(addr)] = u16(val)

            @staticmethod
            def raw_read_once_u8(addr):
                return u8(hw.mem.get(u64(addr), 0))

            @staticmethod
            def raw_write_once_u8(addr, val):
                hw.mem[u64(addr)] = u8(val)

            @staticmethod
            def raw_atomic_load_relaxed_u64(addr):
                return hw.mem.get(u64(addr), 0)

            @staticmethod
            def raw_ldar_u64(addr):
                return hw.mem.get(u64(addr), 0)

            @staticmethod
            def raw_stlr_u64(addr, val):
                hw.mem[u64(addr)] = u64(val)

            @staticmethod
            def raw_stlr_u16(addr, val):
                hw.mem[u64(addr)] = u16(val)

            @staticmethod
            def raw_lse_cas_acqrel_u64(addr, expected, desired):
                k = u64(addr)
                prev = hw.mem.get(k, 0)
                if prev == u64(expected):
                    hw.mem[k] = u64(desired)
                return prev

            @staticmethod
            def raw_lse_swp_acqrel_u64(addr, val):
                k = u64(addr)
                prev = hw.mem.get(k, 0)
                hw.mem[k] = u64(val)
                return prev

            @staticmethod
            def raw_mrs_sys(reg):
                return hw.sysregs.get(u32(reg), 0)

            @staticmethod
            def raw_msr_sys(reg, val):
                r = u32(reg)
                v = u64(val)
                hw.sysregs[r] = v
                tpidr_el1_reg = (3 << 14) | (0 << 11) | (13 << 7) | (0 << 3) | 4
                cpacr_reg = (3 << 14) | (0 << 11) | (1 << 7) | (0 << 3) | 2
                ttbr0_reg = (3 << 14) | (0 << 11) | (2 << 7) | (0 << 3) | 0
                if r == tpidr_el1_reg:
                    hw.per_core_addr = v
                elif r == cpacr_reg and (v & ((3 << 20) | (3 << 16))) == 0:
                    hw.fp_sve_cleared += 1
                elif r == ttbr0_reg:
                    tpidr_el0_reg = (3 << 14) | (3 << 11) | (13 << 7) | (0 << 3) | 2
                    tpidrro_el0_reg = (3 << 14) | (3 << 11) | (13 << 7) | (0 << 3) | 3
                    hw.switch_calls.append((
                        hw.sysregs.get(tpidr_el0_reg, 0),
                        hw.sysregs.get(tpidrro_el0_reg, 0),
                        v & 0x0000_FFFF_FFFF_F000,
                        u16((v >> 48) & 0xFFFF),
                    ))

            @staticmethod
            def raw_isb():
                return None

            @staticmethod
            def raw_csdb():
                return None

            @staticmethod
            def raw_dsb_ish():
                return None

            @staticmethod
            def raw_tlbi_vae1is(operand):
                op = u64(operand)
                hw.tlbi_vae1is_calls.append((u16((op >> 48) & 0xFFFF), u64((op & 0x0000_0FFF_FFFF_FFFF) << 12)))

            @staticmethod
            def raw_tlbi_vmalle1is():
                hw.tlbi_vmalle1is_calls += 1

            @staticmethod
            def raw_tlbi_aside1is(operand):
                hw.tlbi_aside1is_calls.append(u16((u64(operand) >> 48) & 0xFFFF))

            @staticmethod
            def raw_set_pan(_val):
                return None

            @staticmethod
            def raw_daif_get():
                return 0

            @staticmethod
            def raw_daif_set(_mask):
                return None

            @staticmethod
            def raw_daif_clr(_mask):
                return None

            @staticmethod
            def raw_eret():
                hw.eret_calls += 1

        return Intrinsics()

    def __getattr__(self, name):
        if name in self.ns:
            return self.ns[name]
        raise AttributeError(name)

    @staticmethod
    def _res(x):
        return x.get() if type(x) is StvRef else x

    @staticmethod
    def _get_ref(x):
        return x.get() if type(x) is StvRef else x

    @staticmethod
    def _set_ref(x, v):
        x.set(clone_val(v))

    @staticmethod
    def _set_idx(obj, idx, v):
        (obj.get() if type(obj) is StvRef else obj)[idx] = clone_val(v)

    @staticmethod
    def _set_fld(obj, fld, v):
        (obj.get() if type(obj) is StvRef else obj)[fld] = clone_val(v)

    @staticmethod
    def _get_fld(obj, fld):
        val = obj.get() if type(obj) is StvRef else obj
        if isinstance(val, (StvEnum, CompiledStvMod, type)):
            return getattr(val, fld)
        return val[fld]

    @staticmethod
    def _call_method(recv, mname, *args):
        r = recv.get() if type(recv) is StvRef else recv
        if isinstance(r, (StvEnum, CompiledStvMod, type)):
            return getattr(r, mname)(*args)
        if not isinstance(r, dict):
            return getattr(r, mname)(*args)
        return getattr(r["__cls__"], mname)(r, *args)

    @staticmethod
    def _mkref_idx(obj_fn, idx_val):
        return StvRef(
            lambda: CompiledStvMod._res(obj_fn())[idx_val],
            lambda v: CompiledStvMod._res(obj_fn()).__setitem__(idx_val, v),
        )

    @staticmethod
    def _mkref_fld(obj_fn, fld):
        return StvRef(
            lambda: CompiledStvMod._res(obj_fn())[fld],
            lambda v: CompiledStvMod._res(obj_fn()).__setitem__(fld, v),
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
        if ty == "u64" or ty == "usize":
            return f"(({code}) & 18446744073709551615)"
        if ty in ("i32", "i64", "isize"):
            return f"{ty}({code})"
        return code

    def _safe_name(self, name):
        if name in ("def", "class", "import", "from", "pass", "in", "is", "lambda", "global", "nonlocal", "with", "as", "assert", "del", "elif", "except", "finally", "raise", "try", "yield", "and", "or", "not"):
            return "_stv_" + name
        return name

    def _emit_fn(self, fname, params, body, const_params=None, indent=0, method_struct=None):
        pad = "    " * indent
        env = {}
        pnames = []
        if const_params:
            for cp in const_params:
                pnames.append(self._safe_name(cp))
                env[cp] = "u32"
        for pn, pt in params:
            sn = self._safe_name(pn)
            pnames.append(sn)
            env[pn] = pt
        out = [f"{pad}def {fname}({', '.join(pnames)}):"]
        self._tmp_id = 0
        self._emit_block(body, env, out, indent + 1)
        if len(out) == 1:
            out.append(pad + "    pass")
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
                if inferred in ("u8", "u16", "u32", "u64", "usize", "i32", "i64", "isize"):
                    rhs = self._wrap_ty(rhs, inferred)
                else:
                    rhs = f"clone_val({rhs})"
                out.append(f"{pad}{sn} = {rhs}")
                if inferred:
                    env[name] = inferred
            elif k == "let_tuple":
                _, names, expr = st
                snames = [self._safe_name(n) for n in names]
                out.append(f"{pad}{', '.join(snames)} = {self._emit_expr(expr, env)}")
            elif k == "let_else":
                _, pat_enum, pat_var, bind, expr, else_blk, _is_mut_b = st
                t = self._tmp()
                out.append(f"{pad}{t} = {self._emit_expr(expr, env)}")
                out.append(f"{pad}if _stv_match_var({t}, {pat_enum!r}, {pat_var!r}):")
                if isinstance(bind, tuple):
                    bnames = ", ".join(self._safe_name(b) for b in bind)
                    out.append(f"{pad}    {bnames} = clone_val({t}.value)")
                elif bind != "_":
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
                    if t in ("u8", "u16", "u32", "u64", "usize", "i32", "i64", "isize"):
                        out.append(f"{pad}{sn} = {self._wrap_ty(rval, t)}")
                    else:
                        out.append(f"{pad}{sn} = clone_val({rval})")
                elif lk == "deref":
                    out.append(f"{pad}_stv_set_ref({self._emit_expr(lhs[1], env)}, {rval})")
                elif lk == "index":
                    out.append(f"{pad}_stv_set_idx({self._emit_expr(lhs[1], env)}, {self._emit_expr(lhs[2], env)}, {rval})")
                elif lk == "field":
                    out.append(f"{pad}_stv_set_fld({self._emit_expr(lhs[1], env)}, {lhs[2]!r}, {rval})")
            elif k == "return":
                _, expr = st
                if expr is None:
                    out.append(f"{pad}return None")
                else:
                    out.append(f"{pad}return clone_val({self._emit_expr(expr, env)})")
            elif k == "break":
                out.append(f"{pad}break")
            elif k == "continue":
                out.append(f"{pad}continue")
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
                        out.append(f"{pad}{kw} _stv_match_var({t}, {ename!r}, {tag!r}):")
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
            return f"_stv_mkref_idx(lambda: {self._emit_expr(expr[1], env)}, {self._emit_expr(expr[2], env)})"
        if k == "field":
            return f"_stv_mkref_fld(lambda: {self._emit_expr(expr[1], env)}, {expr[2]!r})"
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
        if k == "tuple":
            return "(" + ", ".join(self._emit_expr(x, env) for x in expr[1]) + ")"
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
            _, sname, flds = expr
            inner = ", ".join(f"{fn!r}: clone_val({self._emit_expr(fe, env)})" for fn, fe in flds)
            return f"StvStruct({{'__type__': {sname!r}, '__cls__': globals().get({sname!r}), {inner}}})"
        if k == "ref":
            return self._emit_ref(expr[2], env)
        if k == "deref":
            return f"_stv_get_ref({self._emit_expr(expr[1], env)})"
        if k == "index":
            return f"_stv_res({self._emit_expr(expr[1], env)})[{self._emit_expr(expr[2], env)}]"
        if k == "slice":
            return f"_stv_res({self._emit_expr(expr[1], env)})[{self._emit_expr(expr[2], env)}:{self._emit_expr(expr[3], env)}]"
        if k == "field":
            obj_e, fld = expr[1], expr[2]
            if obj_e[0] == "var" and obj_e[1] in self.enums:
                if fld == "None":
                    return f"getattr({obj_e[1]}, 'None')"
                return f"{obj_e[1]}.{fld}"
            if obj_e[0] == "var" and obj_e[1] in self.ns and not isinstance(self.ns[obj_e[1]], (int, StvStruct, StvRef)):
                return f"{obj_e[1]}.{fld}"
            return f"_stv_get_fld({self._emit_expr(obj_e, env)}, {fld!r})"
        if k == "cast":
            _, _op, inner, ty = expr
            return self._wrap_ty(self._emit_expr(inner, env), ty)
        if k == "un":
            _, op, inner = expr
            ie = self._emit_expr(inner, env)
            if op == "!":
                return f"(not ({ie}))"
            if op == "~":
                return self._wrap_ty(f"(~({ie}))", self._infer_ty(inner, env) or "u64")
            return f"(-({ie}))"
        if k == "if_expr":
            _, c, te, ee = expr
            return f"(({self._emit_expr(te, env)}) if ({self._emit_expr(c, env)}) else ({self._emit_expr(ee, env)}))"
        if k == "match_expr":
            _, scrut, arms = expr
            se = self._emit_expr(scrut, env)
            res_expr = "None"
            for pat, e in reversed(arms):
                ee = self._emit_expr(e, env)
                if pat[0] == "wild":
                    res_expr = ee
                elif pat[0] == "variant":
                    res_expr = f"(({ee}) if _stv_match_var({se}, {pat[1]!r}, {pat[2]!r}) else ({res_expr}))"
            return res_expr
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
            if op in ("+%", "-%", "*%", "<<") and ty in ("u8", "u16", "u32", "u64", "usize", "i32", "i64", "isize"):
                return self._wrap_ty(res, ty)
            return res
        if k == "generic":
            _, inner, gargs = expr
            return ("__generic_call__", inner, gargs)
        if k == "call":
            _, callee, arg_exprs = expr
            if callee[0] == "generic":
                _, inner_callee, gargs = callee
                if inner_callee[0] == "field" and inner_callee[1][0] == "var" and inner_callee[1][1] == "intrinsics":
                    mname = inner_callee[2]
                    cargs = [self._emit_expr(g, env) for g in gargs if isinstance(g, tuple)]
                    rargs = [self._emit_expr(ae, env) for ae in arg_exprs]
                    return f"intrinsics.{mname}({', '.join(cargs + rargs)})"
                if inner_callee[0] == "var":
                    cargs = [self._emit_expr(g, env) for g in gargs if isinstance(g, tuple)]
                    rargs = [self._emit_expr(ae, env) for ae in arg_exprs]
                    return f"{inner_callee[1]}({', '.join(cargs + rargs)})"
                if inner_callee[0] == "field" and inner_callee[1][0] == "var" and inner_callee[1][1] in self.ns:
                    cargs = [self._emit_expr(g, env) for g in gargs if isinstance(g, tuple)]
                    rargs = [self._emit_expr(ae, env) for ae in arg_exprs]
                    return f"{inner_callee[1][1]}.{inner_callee[2]}({', '.join(cargs + rargs)})"
            if callee[0] == "field":
                recv_e, mname = callee[1], callee[2]
                if mname == "len":
                    return f"len(_stv_res({self._emit_expr(recv_e, env)}))"
                if recv_e[0] == "var" and recv_e[1] in self.enums:
                    args = ", ".join(self._emit_expr(ae, env) for ae in arg_exprs)
                    return f"{recv_e[1]}.{mname}({args})"
                if recv_e[0] == "var" and recv_e[1] in self.methods:
                    args = ", ".join(self._emit_expr(ae, env) for ae in arg_exprs)
                    return f"{recv_e[1]}.{mname}({args})"
                if recv_e[0] == "var" and recv_e[1] in self.ns and not isinstance(self.ns[recv_e[1]], (StvStruct, StvRef, int)):
                    args = ", ".join(self._emit_expr(ae, env) for ae in arg_exprs)
                    return f"{recv_e[1]}.{mname}({args})"
                recv_code = self._emit_expr(recv_e, env)
                args_list = [recv_code, repr(mname)] + [self._emit_expr(ae, env) for ae in arg_exprs]
                return f"_stv_call_method({', '.join(args_list)})"
            if callee[0] == "var":
                args = ", ".join(self._emit_expr(ae, env) for ae in arg_exprs)
                return f"{callee[1]}({args})"
        raise RuntimeError(f"Unsupported expr {expr!r}")


class FakeBarriers:
    def __init__(self, hw):
        self.hw = hw

    def wfi(self):
        self.hw.wfi_calls += 1
        if self.hw.wfi_calls > 1000:
            raise AssertionError("WFI loop guard triggered")
        return None

    @staticmethod
    def wfe():
        return None

    @staticmethod
    def sev():
        return None

    @staticmethod
    def sevl():
        return None

    @staticmethod
    def clrbhb():
        return None

    @staticmethod
    def sb():
        return None

    @staticmethod
    def isb():
        return None

    @staticmethod
    def csdb():
        return None

    @staticmethod
    def compiler_fence():
        return None

    @staticmethod
    def dmb_ish():
        return None

    def dmb_ishst(self):
        self.hw.dmb_ishst_calls += 1

    def dmb_ishld(self):
        self.hw.dmb_ishld_calls += 1

    @staticmethod
    def dsb_ish():
        return None

    @staticmethod
    def dsb_ishst():
        return None

    @staticmethod
    def dsb_sy():
        return None

    @staticmethod
    def dsb_osh():
        return None

    @staticmethod
    def dsb_oshst():
        return None

    @staticmethod
    def dc_cvau_range(_va, _len, _dline):
        return None

    @staticmethod
    def ic_ivau_range(_va, _len, _iline):
        return None

    @staticmethod
    def dc_cvac_range(_base, _len, _line):
        return None

    @staticmethod
    def dc_civac_range(_base, _len, _line):
        return None


class FakeDmaRing:
    MAX_ADDR_USIZE = 0xFFFF_FFFF_FFFF_FFFF
    MAX_ADDR_U64 = 0xFFFF_FFFF_FFFF_FFFF


class FakeMmio:
    @staticmethod
    def open_device_mmio(base, size):
        if base == 0 or size == 0:
            return getattr(StvEnum("Option"), "None")
        return StvEnum("Option").Some(StvStruct({"base": base, "size": size}))


class FakeGicInstance:
    def __init__(self, hw):
        self.hw = hw

    def ack_irq(self):
        if not self.hw.pending_irq_intids:
            return getattr(StvEnum("Option"), "None")
        intid = u32(self.hw.pending_irq_intids.pop(0))
        if intid == 1022 or intid == 1023 or intid >= 1020:
            return getattr(StvEnum("Option"), "None")
        self.hw.gic_acks.append(intid)
        return StvEnum("Option").Some(intid)

    def eoi_irq(self, intid):
        self.hw.gic_eois.append(u32(intid))

    def deactivate_irq(self, intid):
        self.hw.gic_dirs.append(u32(intid))

    def mask_spi_and_wait_rwp(self, intid):
        if self.hw.fail_mask_spi:
            return StvEnum("Result").Err(None)
        self.hw.gic_masked_spis.append(u32(intid))
        return StvEnum("Result").Ok(None)


class FakeGicv3Mod:
    def __init__(self, gic_src, hw):
        self.INTID_SPURIOUS_1022 = 1022
        self.INTID_SPURIOUS_1023 = 1023
        self.hw = hw
        self.Gicv3 = self

    def from_regions(self, gicd, gicr):
        if gicd is None or gicr is None:
            return getattr(StvEnum("Option"), "None")
        return StvEnum("Option").Some(FakeGicInstance(self.hw))

    @staticmethod
    def is_spurious_intid(intid):
        return intid == 1022 or intid == 1023

    @staticmethod
    def is_valid_ack_intid(intid):
        return intid < 1020


def load_kernel_system(overrides=None):
    overrides = overrides or {}
    sources = {
        "trap_frame": overrides.get("trap_frame", TRAP_FRAME_STV.read_text(encoding="utf-8")),
        "sysreg": overrides.get("sysreg", SYSREG_STV.read_text(encoding="utf-8")),
        "hw_state": overrides.get("hw_state", HW_STATE_STV.read_text(encoding="utf-8")),
        "slab": overrides.get("slab", SLAB_STV.read_text(encoding="utf-8")),
        "vmsa": overrides.get("vmsa", VMSA_STV.read_text(encoding="utf-8")),
        "sched": overrides.get("sched", SCHED_STV.read_text(encoding="utf-8")),
        "cap": overrides.get("cap", CAP_STV.read_text(encoding="utf-8")),
        "broker": overrides.get("broker", BROKER_STV.read_text(encoding="utf-8")),
        "trap_dispatch": overrides.get("trap_dispatch", TRAP_DISPATCH_STV.read_text(encoding="utf-8")),
        "entry": overrides.get("entry", ENTRY_STV.read_text(encoding="utf-8")),
    }
    hw = FakeHwState()
    shared = {
        "barriers": FakeBarriers(hw),
        "dma_ring": FakeDmaRing(),
        "mmio": FakeMmio(),
        "gicv3": FakeGicv3Mod(GICV3_STV.read_text(encoding="utf-8"), hw),
        "smmuv3": object(),
    }
    sys_mods = {"hw": hw}
    for name in ("trap_frame", "sysreg", "hw_state", "slab", "vmsa", "sched", "cap", "broker", "trap_dispatch", "entry"):
        mod = CompiledStvMod(sources[name], name, shared, hw)
        shared[name] = mod
        sys_mods[name] = mod
    return sys_mods


def check_hygiene_and_vectors_abi():
    r = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "lint_stave.py"), "kernel/hal", "kernel/core"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, f"lint_stave failed:\n{r.stdout}\n{r.stderr}"
    r2 = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "ci" / "check_repo_hygiene.py")],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    assert r2.returncode == 0, f"check_repo_hygiene failed:\n{r2.stdout}\n{r2.stderr}"
    vec = VECTORS_S.read_text(encoding="utf-8")
    assert "sub sp, sp, 304" in vec
    assert "mov x0, sp" in vec
    assert "bl el1_trap_dispatch" in vec
    assert "mov x1, \\idx" in vec
    tf_txt = TRAP_FRAME_STV.read_text(encoding="utf-8")
    assert tf_txt.count("total > MAX_KERNEL_FLAT_ELEM_BYTES") >= 2
    assert "raw_eret" not in SYSREG_STV.read_text(encoding="utf-8")
    assert "raw_eret" not in ENTRY_STV.read_text(encoding="utf-8")
    td_txt = TRAP_DISPATCH_STV.read_text(encoding="utf-8")
    el1_disp_m = re.search(r"pub extern \"C\" fn el1_trap_dispatch\b.*", td_txt, re.S)
    assert el1_disp_m and "TrapKernelState" not in el1_disp_m.group(0)
    ent_txt = ENTRY_STV.read_text(encoding="utf-8")
    kern_ent_m = re.search(r"extern \"C\" fn kernel_entry\b.*", ent_txt, re.S)
    assert kern_ent_m and "TrapKernelState" not in kern_ent_m.group(0) and "mcs_init" not in kern_ent_m.group(0)
    for path in (TRAP_FRAME_STV, SYSREG_STV, SLAB_STV, VMSA_STV, SCHED_STV, TRAP_DISPATCH_STV, ENTRY_STV, Path(__file__).resolve()):
        txt = path.read_text(encoding="utf-8")
        for lineno, line in enumerate(txt.splitlines(), 1):
            assert SLASH2 not in line, f"line comment in {path}:{lineno}"
            assert BOPEN not in line and BCLOSE not in line, f"block comment in {path}:{lineno}"
            assert HASH_CH not in line, f"hash comment in {path}:{lineno}"
            assert DASHDASH not in line, f"dash comment in {path}:{lineno}"
            assert LOPEN not in line, f"lean comment in {path}:{lineno}"


def make_el0_env(m):
    slab = m["slab"]
    vmsa = m["vmsa"]
    sched = m["sched"]
    entry = m["entry"]
    td = m["trap_dispatch"]
    hw = m["hw"]

    pool = slab.phys_pool_init()
    ok_seed = slab.phys_page_seed(pool, 0x4100_0000, 64)
    assert ok_seed
    va_base = 0xFFFF_8000_4100_0000
    assert slab.phys_page_bind_va(pool, va_base)
    asid_alloc = vmsa.asid_alloc_init()
    kstate = td.trap_state_init(0x0800_0000, 0x080A_0000, 625000, 10_000_000, False)

    c1 = slab.phys_alloc_page(pool).value
    s1 = slab.phys_alloc_page(pool).value
    cfg1_opt = entry.prepare_el0_entry(
        pool, asid_alloc, kstate.sched, 0, c1, s1, 0x0040_0000, 0x0040_2000, 1
    )
    assert cfg1_opt.tag == "Some"
    cfg1 = cfg1_opt.value

    c2 = slab.phys_alloc_page(pool).value
    s2 = slab.phys_alloc_page(pool).value
    cfg2_opt = entry.prepare_el0_entry(
        pool, asid_alloc, kstate.sched, 1, c2, s2, 0x0050_0000, 0x0050_2000, 2
    )
    assert cfg2_opt.tag == "Some"
    cfg2 = cfg2_opt.value
    kstate.sched.tasks[0].gprs[1] = 0x1111_2222_3333_4444
    kstate.sched.tasks[1].gprs[1] = 0xAAAA_BBBB_CCCC_DDDD
    kstate.sched.tasks[0].tpidr_el0 = 0x1000_1000
    kstate.sched.tasks[1].tpidr_el0 = 0x2000_2000
    kstate.sched.tasks[1].tpidrro_el0 = 0x2000_3000
    kstate.sched.tasks[0].quantum_ticks = 1
    kstate.sched.tasks[0].ticks_left = 1
    kstate.sched.tasks[1].quantum_ticks = 1
    kstate.sched.tasks[1].ticks_left = 1
    kstate.sched.active_idx = 0
    return pool, asid_alloc, kstate, cfg1, cfg2, hw


def test_golden_behaviors(m):
    tf_mod = m["trap_frame"]
    sr_mod = m["sysreg"]
    slab = m["slab"]
    vmsa = m["vmsa"]
    cap = m["cap"]
    td = m["trap_dispatch"]
    entry = m["entry"]

    pool, _asid_alloc, kstate, cfg1, cfg2, hw = make_el0_env(m)

    pte1 = vmsa.lookup_el0_leaf_pte(
        StvStruct({"domain_id": 1, "asid": cfg1.asid, "l0_pa": cfg1.ttbr0_pa}),
        pool,
        0x0040_0000,
    ).value
    assert (pte1 & vmsa.PTE_NG) != 0
    assert (pte1 & vmsa.PTE_PXN) != 0
    assert (pte1 & vmsa.PTE_UXN) == 0
    assert vmsa.verify_el0_leaf_pte(pte1)

    pte1_stk = vmsa.lookup_el0_leaf_pte(
        StvStruct({"domain_id": 1, "asid": cfg1.asid, "l0_pa": cfg1.ttbr0_pa}),
        pool,
        0x0040_1000,
    ).value
    assert (pte1_stk & vmsa.PTE_NG) != 0
    assert (pte1_stk & vmsa.PTE_PXN) != 0
    assert (pte1_stk & vmsa.PTE_UXN) != 0
    assert vmsa.verify_el0_leaf_pte(pte1_stk)

    frame = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg1, frame)
    frame.gprs[1] = 0x1111_2222_3333_4444
    frame.tpidr_el0 = 0x1000_1000

    h_ipc = cap.cspace_insert(kstate.cspace, cap.CapKind.Endpoint, 77, cap.RIGHT_READ | cap.RIGHT_WRITE, 1).value
    frame.esr_el1 = 0x15 << 26
    frame.gprs[8] = td.SYS_CAP_IPC_SEND
    frame.gprs[0] = h_ipc.slot
    frame.gprs[1] = h_ipc.gen
    frame.gprs[2] = 0xDEAD_BEEF
    res = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res == td.TrapOutcome.ReturnSameTask
    assert frame.gprs[0] == 0
    assert kstate.last_ipc_tag == 0xDEAD_BEEF

    frame.gprs[8] = td.SYS_CAP_IPC_RECV
    frame.gprs[0] = h_ipc.slot
    frame.gprs[1] = h_ipc.gen
    res = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res == td.TrapOutcome.ReturnSameTask
    assert frame.gprs[0] == 0xDEAD_BEEF

    frame.gprs[8] = td.SYS_LINUX_GETPID
    res = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res == td.TrapOutcome.ReturnSameTask
    assert frame.gprs[0] == 1

    h_dom2_ro = cap.cspace_insert(kstate.cspace, cap.CapKind.Endpoint, 88, cap.RIGHT_WRITE, 2).value
    frame.gprs[8] = td.SYS_CAP_IPC_SEND
    frame.gprs[0] = h_dom2_ro.slot
    frame.gprs[1] = h_dom2_ro.gen
    frame.gprs[2] = 0x5555
    res_cross = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res_cross == td.TrapOutcome.ReturnSameTask
    assert frame.gprs[0] == td.ERR_ACCES

    frame.gprs[8] = 400
    res_enosys = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res_enosys == td.TrapOutcome.ReturnSameTask
    assert frame.gprs[0] == td.ERR_NOSYS

    frame.gprs[8] = td.SYS_FUTEX_WAIT
    frame.gprs[0] = 55
    frame.gprs[1] = 16
    frame.gprs[2] = 1
    frame.gprs[3] = 2
    res_fw_mismatch = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res_fw_mismatch == td.TrapOutcome.ReturnSameTask
    assert frame.gprs[0] == td.ERR_AGAIN
    assert kstate.sched.tasks[0].runnable

    frame.gprs[8] = td.SYS_FUTEX_WAIT
    frame.gprs[0] = 55
    frame.gprs[1] = 16
    frame.gprs[2] = 1
    frame.gprs[3] = 1
    res_fw_block = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res_fw_block == td.TrapOutcome.SwitchedContext
    assert not kstate.sched.tasks[0].runnable
    assert kstate.sched.active_idx == 1
    assert frame.elr_el1 == 0x0050_0000

    frame.gprs[8] = td.SYS_FUTEX_WAKE
    frame.gprs[0] = 55
    frame.gprs[1] = 16
    frame.gprs[2] = 1
    res_fwake_wrong_dom = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res_fwake_wrong_dom == td.TrapOutcome.ReturnSameTask
    assert frame.gprs[0] == 0
    assert not kstate.sched.tasks[0].runnable

    kstate.sched.tasks[1].domain_id = 1
    frame.gprs[8] = td.SYS_FUTEX_WAKE
    frame.gprs[0] = 55
    frame.gprs[1] = 16
    frame.gprs[2] = 1
    res_fwake_ok = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res_fwake_ok == td.TrapOutcome.ReturnSameTask
    assert frame.gprs[0] == 1
    assert kstate.sched.tasks[0].runnable
    kstate.sched.tasks[1].domain_id = 2

    kstate.sched.active_idx = 0
    assert entry.prepare_el0_frame(cfg1, frame)
    frame.gprs[1] = 0x1111_2222_3333_4444
    frame.tpidr_el0 = 0x1000_1000

    kstate.injected_intid = 1023
    res_spur = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_IRQ, kstate)
    assert res_spur == td.TrapOutcome.ReturnSameTask
    assert kstate.sched.active_idx == 0

    kstate.injected_intid = td.INTID_NS_PHYS_TIMER
    res_irq = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_IRQ, kstate)
    assert res_irq == td.TrapOutcome.SwitchedContext
    assert kstate.sched.active_idx == 1
    assert kstate.timer_rearm_count == 1
    assert kstate.last_eoi_intid == 30
    assert kstate.last_dir_intid == 30
    assert kstate.last_ttbr0_switched == cfg2.ttbr0_pa
    assert kstate.last_asid_switched == cfg2.asid
    assert frame.elr_el1 == 0x0050_0000
    assert frame.sp_el0 == 0x0050_2000
    assert frame.gprs[1] == 0xAAAA_BBBB_CCCC_DDDD
    assert frame.tpidr_el0 == 0x2000_2000

    kstate.injected_intid = td.INTID_VIRT_TIMER
    res_irq2 = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_IRQ, kstate)
    assert res_irq2 == td.TrapOutcome.SwitchedContext
    assert kstate.sched.active_idx == 0
    assert kstate.timer_rearm_count == 2
    assert kstate.last_eoi_intid == 27
    assert frame.elr_el1 == 0x0040_0000
    assert frame.gprs[0] == 0
    assert frame.gprs[1] == 0x1111_2222_3333_4444
    assert frame.tpidr_el0 == 0x1000_1000

    frame.esr_el1 = td.EC_DABT_LOWER << 26
    frame.far_el1 = 0x0000_0000_9999_0000
    res_fault = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res_fault == td.TrapOutcome.KilledDomainSwitched
    assert kstate.sched.tasks[0].killed
    assert not kstate.sched.tasks[0].runnable
    assert kstate.last_killed_domain == 1
    assert kstate.sched.active_idx == 1
    assert frame.elr_el1 == 0x0050_0000

    assert td.validate_vectors_return_safe(td.TrapOutcome.KilledDomainSwitched, frame)
    frame.esr_el1 = td.EC_BTI << 26
    res_fault2 = td.trap_dispatch_snapshot(frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res_fault2 == td.TrapOutcome.NoRunnableTasks
    assert kstate.sched.tasks[1].killed
    assert frame.elr_el1 == 0
    assert not td.validate_vectors_return_safe(res_fault2, frame)

    free_page = slab.phys_alloc_page(pool).value
    free_va = slab.phys_page_pa_to_va(pool, free_page).value
    hw.write_u64(free_va, 0xCAFE_BABE_1234_5678)
    hw.write_u64(free_va + 4088, 0xDEAD_C0DE_8765_4321)
    assert slab.phys_free_page(pool, free_page)
    assert hw.read_u64(free_va) == 0
    assert hw.read_u64(free_va + 4088) == 0
    assert not slab.phys_free_page(pool, free_page)

    per_core_va = 0xFFFF_8000_4009_0000
    arena_va = 0xFFFF_8000_4120_0000
    frame_sp = 0xFFFF_8000_400A_0000
    assert hw.bind_per_core_addr(per_core_va)
    hw.write_u64(per_core_va + td.PER_CORE_TRAP_STATE_OFF, arena_va)
    assert td.el1_trap_dispatch(0, td.VEC_EL0_A64_SYNC) == 1
    assert td.el1_trap_dispatch(0xFFFF_8000_400A_0008, td.VEC_EL0_A64_SYNC) == 1
    assert td.el1_trap_dispatch(0x0000_0000_400A_0000, td.VEC_EL0_A64_SYNC) == 1
    tf_opened = tf_mod.TrapFrame.open(frame_sp).value
    snap_out = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg1, snap_out)
    snap_out.gprs[0] = 0x1234_5678_9ABC_DEF0
    snap_out.gprs[30] = 0x0040_0ABC
    snap_out.tpidr_el0 = 0x1000_1000
    assert tf_mod.TrapFrame.store_snapshot(tf_opened, snap_out)
    assert hw.read_u64(frame_sp + 0) == 0x1234_5678_9ABC_DEF0
    assert hw.read_u64(frame_sp + 240) == 0x0040_0ABC
    assert hw.read_u64(frame_sp + 248) == 0x0040_2000
    assert hw.read_u64(frame_sp + 256) == 0x0040_0000
    assert hw.read_u64(frame_sp + 264) == 0
    assert hw.read_u64(frame_sp + 288) == 0x1000_1000
    assert hw.read_u64(frame_sp + 296) == 0
    snap_in = tf_mod.TrapFrame.load_snapshot(tf_opened).value
    assert snap_in.gprs[0] == 0x1234_5678_9ABC_DEF0
    assert snap_in.gprs[30] == 0x0040_0ABC
    assert snap_in.sp_el0 == 0x0040_2000
    assert snap_in.elr_el1 == 0x0040_0000

    _p3, _a3, ks_e2e, cfg_e1, cfg_e2, _hw3 = make_el0_env(m)
    arena = td.trap_arena_from_base(arena_va).value
    hdr_e2e = td.trap_hdr_init(0x0800_0000, 0x080A_0000, 625000, 10_000_000, False)
    assert tf_mod.store_kernel_flat(arena.hdr_va, hdr_e2e)
    assert tf_mod.store_kernel_flat_elem(arena.tasks_va, 0, ks_e2e.sched.tasks[0])
    assert tf_mod.store_kernel_flat_elem(arena.tasks_va, 1, ks_e2e.sched.tasks[1])
    assert tf_mod.store_kernel_flat_elem(arena.waiters_va, 0, ks_e2e.broker.waiters[0])
    tf_e2e = tf_mod.TrapFrame.open(frame_sp).value
    snap_e2e = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_e1, snap_e2e)
    snap_e2e.gprs[1] = 0x1111_2222_3333_4444
    snap_e2e.tpidr_el0 = 0x1000_1000
    snap_e2e.gprs[8] = td.SYS_LINUX_GETPID
    assert tf_mod.TrapFrame.store_snapshot(tf_e2e, snap_e2e)
    hw.write_u64(frame_sp + tf_mod.TF_OFF_ESR_EL1, 0x15 << 26)
    hw.write_u64(frame_sp + tf_mod.TF_OFF_FAR_EL1, 0)
    assert td.el1_trap_dispatch(frame_sp, td.VEC_EL0_A64_SYNC) == 0
    assert hw.read_u64(frame_sp + 0) == 1

    hw.write_u64(frame_sp + 8 * 8, td.SYS_FUTEX_WAIT)
    hw.write_u64(frame_sp + 0, 99)
    hw.write_u64(frame_sp + 8, 8)
    hw.write_u64(frame_sp + 16, 42)
    hw.write_u64(frame_sp + 24, 42)
    assert td.el1_trap_dispatch(frame_sp, td.VEC_EL0_A64_SYNC) == 0
    t0_blocked = tf_mod.load_kernel_flat_elem(arena.tasks_va, 0, ks_e2e.sched.tasks[0]).value
    assert not t0_blocked.runnable
    assert hw.read_u64(frame_sp + 256) == 0x0050_0000

    t1_same_dom = tf_mod.load_kernel_flat_elem(arena.tasks_va, 1, ks_e2e.sched.tasks[1]).value
    t1_same_dom.domain_id = 1
    assert tf_mod.store_kernel_flat_elem(arena.tasks_va, 1, t1_same_dom)
    hw.write_u64(frame_sp + 8 * 8, td.SYS_FUTEX_WAKE)
    hw.write_u64(frame_sp + 0, 99)
    hw.write_u64(frame_sp + 8, 8)
    hw.write_u64(frame_sp + 16, 1)
    assert td.el1_trap_dispatch(frame_sp, td.VEC_EL0_A64_SYNC) == 0
    assert hw.read_u64(frame_sp + 0) == 1
    t0_woken = tf_mod.load_kernel_flat_elem(arena.tasks_va, 0, ks_e2e.sched.tasks[0]).value
    assert t0_woken.runnable

    t1_restore = tf_mod.load_kernel_flat_elem(arena.tasks_va, 1, ks_e2e.sched.tasks[1]).value
    t1_restore.domain_id = 2
    assert tf_mod.store_kernel_flat_elem(arena.tasks_va, 1, t1_restore)
    hdr_before_irq = tf_mod.load_kernel_flat(arena.hdr_va, hdr_e2e).value
    hdr_before_irq.injected_intid = td.INTID_NS_PHYS_TIMER
    assert tf_mod.store_kernel_flat(arena.hdr_va, hdr_before_irq)
    assert td.el1_trap_dispatch(frame_sp, td.VEC_EL0_A64_IRQ) == 0
    assert hw.read_u64(frame_sp + 248) == 0x0040_2000
    assert hw.read_u64(frame_sp + 256) == 0x0040_0000
    assert hw.read_u64(frame_sp + 288) == 0x1000_1000
    hdr_after_irq = tf_mod.load_kernel_flat(arena.hdr_va, hdr_e2e).value
    assert hdr_after_irq.active_idx == 0
    assert hdr_after_irq.last_eoi_intid == 30
    assert hdr_after_irq.timer_rearm_count == 1
    assert hdr_after_irq.last_ttbr0_switched == cfg_e1.ttbr0_pa
    assert hdr_after_irq.last_asid_switched == cfg_e1.asid

    assert entry.stage_el0_trap_return(cfg1, frame_sp)
    assert sr_mod.write_vbar_el1(0xFFFF_8000_4008_0800)
    assert sr_mod.msr_sys_reg(sr_mod.ELR_EL1, 0x0040_0000)
    assert sr_mod.msr_sys_reg(sr_mod.SPSR_EL1, 0)
    assert sr_mod.msr_sys_reg(sr_mod.SP_EL0, 0x0040_2000)
    assert sr_mod.msr_sys_reg(sr_mod.TTBR0_EL1, cfg1.ttbr0_pa | (cfg1.asid << 48))
    assert sr_mod.validate_el0_eret_regs()

    assert vmsa.MAIR_EL1_VALUE == 0x44FF
    assert vmsa.MAIR_IDX_NORMAL_WB == 0
    assert vmsa.MAIR_IDX_NORMAL_NC == 1
    assert vmsa.MAIR_IDX_DEVICE_NGNRNE == 2

    _phw, _ahw, ks_hw, cfg_hw1, cfg_hw2, hw_bus = make_el0_env(m)
    arena_hw_va = 0xFFFF_8000_4124_0000
    per_core_hw_va = 0xFFFF_8000_4009_4000
    frame_hw_sp = 0xFFFF_8000_400A_4000
    assert hw_bus.bind_per_core_addr(per_core_hw_va)
    hw_bus.write_u64(per_core_hw_va + td.PER_CORE_TRAP_STATE_OFF, arena_hw_va)
    arena_hw = td.trap_arena_from_base(arena_hw_va).value
    hdr_hw = td.trap_hdr_init(0x0800_0000, 0x080A_0000, 625000, 10_000_000, True)
    assert tf_mod.store_kernel_flat(arena_hw.hdr_va, hdr_hw)
    assert tf_mod.store_kernel_flat_elem(arena_hw.tasks_va, 0, ks_hw.sched.tasks[0])
    assert tf_mod.store_kernel_flat_elem(arena_hw.tasks_va, 1, ks_hw.sched.tasks[1])
    tf_hw = tf_mod.TrapFrame.open(frame_hw_sp).value
    snap_hw = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_hw1, snap_hw)
    assert tf_mod.TrapFrame.store_snapshot(tf_hw, snap_hw)

    hw_bus.pending_irq_intids.append(td.INTID_NS_PHYS_TIMER)
    assert td.el1_trap_dispatch(frame_hw_sp, td.VEC_EL0_A64_IRQ) == 0
    assert len(hw_bus.gic_eois) > 0 and hw_bus.gic_eois[-1] == 30
    assert len(hw_bus.gic_dirs) > 0 and hw_bus.gic_dirs[-1] == 30
    assert sr_mod.CNTP_TVAL_EL0 in hw_bus.sysregs and hw_bus.sysregs[sr_mod.CNTP_TVAL_EL0] == 625000
    assert hw_bus.fp_sve_cleared >= 1

    hw_bus.pending_irq_intids.append(td.INTID_VIRT_TIMER)
    assert td.el1_trap_dispatch(frame_hw_sp, td.VEC_EL0_A64_IRQ) == 0
    assert len(hw_bus.gic_eois) > 0 and hw_bus.gic_eois[-1] == 27
    assert len(hw_bus.gic_dirs) > 0 and hw_bus.gic_dirs[-1] == 27
    assert sr_mod.CNTV_TVAL_EL0 in hw_bus.sysregs and hw_bus.sysregs[sr_mod.CNTV_TVAL_EL0] == 625000

    hw_bus.pending_irq_intids.append(40)
    assert td.el1_trap_dispatch(frame_hw_sp, td.VEC_EL0_A64_IRQ) == 0
    assert 40 in hw_bus.gic_masked_spis
    assert len(hw_bus.gic_eois) > 0 and hw_bus.gic_eois[-1] == 40
    assert len(hw_bus.gic_dirs) > 0 and hw_bus.gic_dirs[-1] == 40

    snap_el1_spx = tf_mod.blank_snapshot()
    snap_el1_spx.spsr_el1 = 0x3C5
    snap_el1_spx.elr_el1 = 0xFFFF_8000_4008_1000
    snap_el1_spx.esr_el1 = (0x15 << 26) | 0x42
    assert td.trap_dispatch_snapshot(snap_el1_spx, td.VEC_EL1_SPX_SYNC, ks_hw) == td.TrapOutcome.El1SyncHandled
    assert snap_el1_spx.spsr_el1 == 0x3C5

    assert entry.prepare_el0_frame(cfg_hw1, snap_hw)
    snap_hw.esr_el1 = 0x15 << 26
    snap_hw.gprs[8] = td.SYS_LINUX_EXIT
    snap_hw.gprs[0] = 7
    assert tf_mod.TrapFrame.store_snapshot(tf_hw, snap_hw)
    assert hw_bus.tlbi_aside1is_calls == []
    assert td.el1_trap_dispatch(frame_hw_sp, td.VEC_EL0_A64_SYNC) == 0
    assert cfg_hw1.asid in hw_bus.tlbi_aside1is_calls

    sched_mod = m["sched"]
    cap_mod = m["cap"]
    broker_mod = m["broker"]
    t_sat = sched_mod.sched_blank_context()
    t_sat.budget_ns = 500
    t_sat.period_ns = 200
    t_sat.next_replenish_ns = 100
    sched_mod.sched_task_replenish(t_sat, 0xFFFF_FFFF_FFFF_FFC0)
    assert t_sat.remaining_ns == 200
    assert t_sat.next_replenish_ns == 0xFFFF_FFFF_FFFF_FFFF

    cs_rt = cap_mod.cspace_new()
    h_root = cap_mod.cspace_insert(cs_rt, cap_mod.CapKind.Endpoint, 11, cap_mod.RIGHT_GRANT | cap_mod.RIGHT_REVOKE | cap_mod.RIGHT_READ | cap_mod.RIGHT_WRITE, 1).value
    h_child = cap_mod.cspace_attenuate(cs_rt, h_root, cap_mod.RIGHT_READ | cap_mod.RIGHT_WRITE, 2).value
    rev_res = cap_mod.cspace_revoke_subtree(cs_rt, h_root)
    assert rev_res.tag == "Ok" and rev_res.value == 1
    assert cap_mod.cspace_lookup(cs_rt, h_root, cap_mod.RIGHT_READ).tag == "Ok"
    assert cap_mod.cspace_lookup(cs_rt, h_child, cap_mod.RIGHT_READ).tag == "Err"
    assert broker_mod.broker_kill_check(cs_rt, h_root, 1).tag == "Err"

    asid_wrap = vmsa.asid_alloc_init()
    asid_wrap.next_asid = asid_wrap.max_asid
    asid_wrap.generation = 0xFFFF_FFFF_FFFF_FFFF
    w_asid, w_gen, w_rolled = vmsa.asid_alloc_next(asid_wrap)
    assert w_rolled and w_asid == 1 and w_gen == 1

    slot_bbm = StvStruct({
        "state": vmsa.PteState.Invalid,
        "pa": 0,
        "attr": vmsa.MemAttr.NormalWB,
        "ap": vmsa.PTE_AP_USER_RO,
        "uxn": False,
        "pxn": True,
        "tlbi_done": False,
        "dsb_done": False,
        "isb_done": False,
    })
    assert vmsa.bbm_make(slot_bbm, 0xFFFF_8000_4100_1000, 0x4100_2000, vmsa.MemAttr.NormalWB, vmsa.PTE_AP_USER_RO, False, True).tag == "Ok"
    assert vmsa.bbm_break(slot_bbm, 0xFFFF_8000_4100_1000).tag == "Ok"
    slot_bbm.state = vmsa.PteState.Invalid
    assert vmsa.bbm_make(slot_bbm, 0xFFFF_8000_4100_1000, 0x4100_3000, vmsa.MemAttr.NormalWB, vmsa.PTE_AP_USER_RO, False, True).tag == "Err"
    slot_bbm.state = vmsa.PteState.Breaking
    assert vmsa.bbm_tlbi_and_sync(slot_bbm, 1, 0x0040_0000).tag == "Ok"
    assert vmsa.bbm_make(slot_bbm, 0xFFFF_8000_4100_1000, 0x4100_3000, vmsa.MemAttr.NormalWB, vmsa.PTE_AP_USER_RO, False, True).tag == "Ok"
    assert not slot_bbm.tlbi_done

    brk_t = broker_mod.broker_new()
    unalign_fk = StvStruct({"backing_obj_id": 55, "byte_offset": 6})
    assert broker_mod.broker_futex_wait(brk_t, unalign_fk, 1, 1).tag == "Err"
    gk1 = StvStruct({"backing_obj_id": 55, "obj_gen": 1, "byte_offset": 8})
    gk2 = StvStruct({"backing_obj_id": 55, "obj_gen": 2, "byte_offset": 8})
    assert broker_mod.broker_futex_wait_gen(brk_t, gk1, 1, 1).tag == "Ok"
    assert broker_mod.broker_futex_wake_gen(brk_t, gk2, 1, 1) == 0
    assert broker_mod.broker_futex_wake_gen(brk_t, gk1, 1, 1) == 1

    ks_hw.hw_mode = True
    hw_bus.fail_mask_spi = True
    hw_bus.pending_irq_intids.append(45)
    assert td.trap_dispatch_snapshot(snap_hw, td.VEC_EL0_A64_IRQ, ks_hw) == td.TrapOutcome.El1FaultHalted
    assert 45 not in hw_bus.gic_eois and 45 not in hw_bus.gic_dirs
    hw_bus.fail_mask_spi = False

    test_fp_neon_golden(m)


def test_fp_neon_golden(m):
    tf_mod = m["trap_frame"]
    sr_mod = m["sysreg"]
    hw_mod = m["hw_state"]
    slab = m["slab"]
    vmsa = m["vmsa"]
    td = m["trap_dispatch"]
    entry = m["entry"]

    assert td.TRAP_ARENA_PAGES == 10
    assert td.ARENA_EXITS_OFF == 0x0400
    assert td.ARENA_PIPES_OFF == 0x0600
    assert td.ARENA_WAITERS_OFF == 0x0A00
    assert td.ARENA_CSPACE_OFF == 0x1200
    assert td.ARENA_TASKS_OFF == 0x2000
    assert td.ARENA_FPSIMD_OFF == 0x5000
    assert td.EC_FP_ASIMD == 0x07
    assert td.EC_SVE == 0x19
    assert hw_mod.FP_SIMD_REG_BYTES == 528
    assert hw_mod.FP_SIMD_SLOT_BYTES == 544
    assert hw_mod.FP_BANK_OFF_FPSR == 512
    assert hw_mod.FP_BANK_OFF_FPCR == 520
    assert hw_mod.FP_BANK_OFF_MIGRATED == 528
    assert hw_mod.FP_BANK_OFF_GEN == 536

    assert sr_mod.write_cpacr_disable_fp_sve()
    assert not sr_mod.is_cpacr_fp_enabled()
    assert sr_mod.msr_sys_reg(sr_mod.CPACR_EL1, sr_mod.CPACR_FPEN_EL0_EL1)
    assert sr_mod.is_cpacr_fp_enabled()
    assert sr_mod.write_cpacr_disable_fp_sve()
    assert not sr_mod.is_cpacr_fp_enabled()
    assert sr_mod.write_cpacr_enable_fp_asimd()
    assert sr_mod.is_cpacr_fp_enabled()

    assert sr_mod.write_fpcr_checked(0xFFFF_FFFF_FFFF_FFFF)
    assert sr_mod.read_fpcr_checked().value == sr_mod.FPCR_ALLOWED_MASK
    assert sr_mod.mrs_sys_reg(sr_mod.FPCR).value == sr_mod.FPCR_ALLOWED_MASK
    assert sr_mod.write_fpsr_checked(0xFFFF_FFFF_FFFF_FFFF)
    assert sr_mod.read_fpsr_checked().value == sr_mod.FPSR_ALLOWED_MASK
    assert sr_mod.mrs_sys_reg(sr_mod.FPSR).value == sr_mod.FPSR_ALLOWED_MASK
    assert hw_mod.zero_hw_fpsr_fpcr()
    assert sr_mod.read_fpsr_checked().value == 0
    assert sr_mod.read_fpcr_checked().value == 0

    direct_bank_va = 0xFFFF_8000_4130_0000
    assert hw_mod.fp_bank_init_migrated_checked(direct_bank_va)
    m["hw"].write_u64(direct_bank_va + 0, 0x1122_3344_5566_7788)
    m["hw"].write_u64(direct_bank_va + 504, 0x8877_6655_4433_2211)
    assert hw_mod.fpsimd_claim_restore_bank(direct_bank_va, True)
    assert m["hw"].read_u64(direct_bank_va + hw_mod.FP_BANK_OFF_MIGRATED) == 0
    assert m["hw"].dmb_ishld_calls >= 1
    assert sr_mod.write_fpsr_checked(0x0800_0004)
    assert sr_mod.write_fpcr_checked(0x0080_0000)
    assert sr_mod.write_cpacr_disable_fp_sve()
    assert hw_mod.fpsimd_release_flush_bank(direct_bank_va, True)
    assert not sr_mod.is_cpacr_fp_enabled()
    assert m["hw"].read_u64(direct_bank_va + hw_mod.FP_BANK_OFF_FPSR) == 0x0800_0004
    assert m["hw"].read_u64(direct_bank_va + hw_mod.FP_BANK_OFF_FPCR) == 0x0080_0000
    assert m["hw"].read_u64(direct_bank_va + hw_mod.FP_BANK_OFF_MIGRATED) == 1
    assert m["hw"].read_u64(direct_bank_va + hw_mod.FP_BANK_OFF_GEN) == 2
    assert m["hw"].dmb_ishst_calls >= 1
    assert hw_mod.fpsimd_claim_restore_bank(direct_bank_va, True)
    assert sr_mod.read_fpsr_checked().value == 0x0800_0004
    assert sr_mod.read_fpcr_checked().value == 0x0080_0000
    assert hw_mod.scrub_fpsimd_bank_checked(direct_bank_va)
    assert m["hw"].read_u64(direct_bank_va + 0) == 0
    assert m["hw"].read_u64(direct_bank_va + 504) == 0
    assert m["hw"].read_u64(direct_bank_va + hw_mod.FP_BANK_OFF_FPSR) == 0
    assert m["hw"].read_u64(direct_bank_va + hw_mod.FP_BANK_OFF_FPCR) == 0
    assert m["hw"].read_u64(direct_bank_va + hw_mod.FP_BANK_OFF_MIGRATED) == 1

    pool, asid_alloc, ks_fp, cfg0, cfg2, hw_fp = make_el0_env(m)
    c1 = slab.phys_alloc_page(pool).value
    s1 = slab.phys_alloc_page(pool).value
    cfg1 = entry.prepare_el0_entry(
        pool, asid_alloc, ks_fp.sched, 2, c1, s1, 0x0060_0000, 0x0060_2000, 1
    ).value
    ks_fp.sched.tasks[0].priority = 10
    ks_fp.sched.tasks[0].elr_el1 = 0x0040_0100
    ks_fp.sched.tasks[1].priority = 5
    ks_fp.sched.tasks[1].elr_el1 = 0x0050_0100
    ks_fp.sched.tasks[2].priority = 10
    ks_fp.sched.tasks[2].elr_el1 = 0x0060_0100
    ks_fp.sched.tasks[2].asid = cfg0.asid
    ks_fp.sched.tasks[2].ttbr0_pa = cfg0.ttbr0_pa
    ks_fp.sched.tasks[2].quantum_ticks = 1
    ks_fp.sched.tasks[2].ticks_left = 1

    per_core_fp_va = 0xFFFF_8000_4009_6000
    arena_fp_va = 0xFFFF_8000_4126_0000
    frame_fp_sp = 0xFFFF_8000_400A_6000
    assert hw_fp.bind_per_core_addr(per_core_fp_va)
    hw_fp.write_u64(per_core_fp_va + td.PER_CORE_TRAP_STATE_OFF, arena_fp_va)
    arena_fp = td.trap_arena_from_base(arena_fp_va).value
    assert arena_fp.fpsimd_va == arena_fp_va + 0x5000
    assert arena_fp.exits_va == arena_fp_va + 0x0400
    bank0_va = td.arena_fp_bank_va(arena_fp, 0).value
    bank1_va = td.arena_fp_bank_va(arena_fp, 1).value
    bank2_va = td.arena_fp_bank_va(arena_fp, 2).value
    assert bank0_va == arena_fp_va + 0x5000
    assert td.arena_fp_bank_va(arena_fp, 31).value == arena_fp_va + 0x5000 + (31 * 544)
    assert td.arena_fp_bank_va(arena_fp, 32).tag == "None"

    hdr_fp = td.trap_hdr_init(0x0800_0000, 0x080A_0000, 625000, 10_000_000, True)
    assert tf_mod.store_kernel_flat(arena_fp.hdr_va, hdr_fp)
    assert tf_mod.store_kernel_flat_elem(arena_fp.tasks_va, 0, ks_fp.sched.tasks[0])
    assert tf_mod.store_kernel_flat_elem(arena_fp.tasks_va, 1, ks_fp.sched.tasks[1])
    assert tf_mod.store_kernel_flat_elem(arena_fp.tasks_va, 2, ks_fp.sched.tasks[2])

    tf_fp = tf_mod.TrapFrame.open(frame_fp_sp).value
    snap_fp = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg0, snap_fp)
    snap_fp.elr_el1 = 0x0040_0100
    snap_fp.tpidr_el0 = 0x1000_1000
    assert sr_mod.write_cpacr_disable_fp_sve()
    assert not sr_mod.is_cpacr_fp_enabled()

    snap_fp.esr_el1 = td.EC_FP_ASIMD << 26
    assert tf_mod.TrapFrame.store_snapshot(tf_fp, snap_fp)
    hw_fp.write_u64(frame_fp_sp + tf_mod.TF_OFF_ESR_EL1, td.EC_FP_ASIMD << 26)
    hw_fp.write_u64(frame_fp_sp + tf_mod.TF_OFF_FAR_EL1, 0)
    assert td.el1_trap_dispatch(frame_fp_sp, td.VEC_EL0_A64_SYNC) == 0
    assert hw_fp.read_u64(frame_fp_sp + tf_mod.TF_OFF_ELR_EL1) == 0x0040_0100
    assert sr_mod.is_cpacr_fp_enabled()
    hdr1 = tf_mod.load_kernel_flat(arena_fp.hdr_va, hdr_fp).value
    assert hdr1.fp_banks_initialized
    assert hdr1.fp_owner_valid
    assert hdr1.fp_owner_slot == 0
    assert hdr1.fp_owner_domain == 1
    assert hdr1.fp_trap_count == 1
    assert hdr1.fp_restore_count == 1
    assert hdr1.fp_save_count == 0
    assert hdr1.fp_pending_restore_va == bank0_va
    assert hdr1.fp_pending_save_va == 0
    assert not hdr1.fp_pending_zero_hw
    assert hw_fp.read_u64(bank0_va + hw_mod.FP_BANK_OFF_MIGRATED) == 0
    assert hw_fp.read_u64(bank2_va + hw_mod.FP_BANK_OFF_MIGRATED) == 1
    t0_after_trap = tf_mod.load_kernel_flat_elem(arena_fp.tasks_va, 0, ks_fp.sched.tasks[0]).value
    assert t0_after_trap.fp_dirty

    assert sr_mod.write_fpsr_checked(0x0800_0010)
    assert sr_mod.write_fpcr_checked(0x0040_0400)
    hw_fp.write_u64(frame_fp_sp + tf_mod.TF_OFF_ESR_EL1, td.EC_SVC_A64 << 26)
    hw_fp.write_u64(frame_fp_sp + 8 * 8, td.SYS_SCHED_YIELD)
    assert td.el1_trap_dispatch(frame_fp_sp, td.VEC_EL0_A64_SYNC) == 0
    hdr2 = tf_mod.load_kernel_flat(arena_fp.hdr_va, hdr_fp).value
    assert hdr2.active_idx == 2
    assert not sr_mod.is_cpacr_fp_enabled()
    assert hdr2.fp_owner_valid and hdr2.fp_owner_slot == 0
    assert hdr2.fp_save_count == 0
    assert hw_fp.read_u64(bank0_va + hw_mod.FP_BANK_OFF_MIGRATED) == 0

    hw_fp.write_u64(frame_fp_sp + tf_mod.TF_OFF_ESR_EL1, td.EC_SVC_A64 << 26)
    hw_fp.write_u64(frame_fp_sp + 8 * 8, td.SYS_SCHED_YIELD)
    assert td.el1_trap_dispatch(frame_fp_sp, td.VEC_EL0_A64_SYNC) == 0
    hdr3 = tf_mod.load_kernel_flat(arena_fp.hdr_va, hdr_fp).value
    assert hdr3.active_idx == 0
    assert sr_mod.is_cpacr_fp_enabled()
    assert sr_mod.read_fpsr_checked().value == 0x0800_0010
    assert sr_mod.read_fpcr_checked().value == 0x0040_0400

    hw_fp.write_u64(frame_fp_sp + tf_mod.TF_OFF_ESR_EL1, td.EC_SVC_A64 << 26)
    hw_fp.write_u64(frame_fp_sp + 8 * 8, td.SYS_SCHED_YIELD)
    assert td.el1_trap_dispatch(frame_fp_sp, td.VEC_EL0_A64_SYNC) == 0
    assert not sr_mod.is_cpacr_fp_enabled()

    hw_fp.write_u64(frame_fp_sp + tf_mod.TF_OFF_ESR_EL1, (td.EC_FP_ASIMD << 26) | 0x01E0_0000)
    assert td.el1_trap_dispatch(frame_fp_sp, td.VEC_EL0_A64_SYNC) == 0
    assert hw_fp.read_u64(frame_fp_sp + tf_mod.TF_OFF_ELR_EL1) == 0x0060_0100
    assert sr_mod.is_cpacr_fp_enabled()
    hdr4 = tf_mod.load_kernel_flat(arena_fp.hdr_va, hdr_fp).value
    assert hdr4.fp_owner_valid and hdr4.fp_owner_slot == 2
    assert hdr4.fp_save_count == 1
    assert hdr4.fp_restore_count == 2
    assert hdr4.fp_pending_save_va == bank0_va
    assert hdr4.fp_pending_restore_va == bank2_va
    assert hw_fp.read_u64(bank0_va + hw_mod.FP_BANK_OFF_FPSR) == 0x0800_0010
    assert hw_fp.read_u64(bank0_va + hw_mod.FP_BANK_OFF_FPCR) == 0x0040_0400
    assert hw_fp.read_u64(bank0_va + hw_mod.FP_BANK_OFF_MIGRATED) == 1
    assert hw_fp.read_u64(bank2_va + hw_mod.FP_BANK_OFF_MIGRATED) == 0
    t0_evicted = tf_mod.load_kernel_flat_elem(arena_fp.tasks_va, 0, ks_fp.sched.tasks[0]).value
    t2_claimed = tf_mod.load_kernel_flat_elem(arena_fp.tasks_va, 2, ks_fp.sched.tasks[2]).value
    assert not t0_evicted.fp_dirty
    assert t2_claimed.fp_dirty

    assert sr_mod.write_fpsr_checked(0x0800_0002)
    assert sr_mod.write_fpcr_checked(0x0080_0100)
    hw_fp.write_u64(frame_fp_sp + tf_mod.TF_OFF_ESR_EL1, td.EC_SVC_A64 << 26)
    hw_fp.write_u64(frame_fp_sp + 8 * 8, td.SYS_SCHED_YIELD)
    assert td.el1_trap_dispatch(frame_fp_sp, td.VEC_EL0_A64_SYNC) == 0
    assert not sr_mod.is_cpacr_fp_enabled()

    t1_prio = tf_mod.load_kernel_flat_elem(arena_fp.tasks_va, 1, ks_fp.sched.tasks[1]).value
    t1_prio.priority = 20
    assert tf_mod.store_kernel_flat_elem(arena_fp.tasks_va, 1, t1_prio)
    hw_fp.pending_irq_intids.append(td.INTID_NS_PHYS_TIMER)
    assert td.el1_trap_dispatch(frame_fp_sp, td.VEC_EL0_A64_IRQ) == 0
    hdr5 = tf_mod.load_kernel_flat(arena_fp.hdr_va, hdr_fp).value
    assert hdr5.active_idx == 1
    assert not hdr5.fp_owner_valid
    assert hdr5.fp_pending_zero_hw
    assert hdr5.fp_pending_save_va == bank2_va
    assert hdr5.fp_save_count == 2
    assert hw_fp.read_u64(bank2_va + hw_mod.FP_BANK_OFF_FPSR) == 0x0800_0002
    assert hw_fp.read_u64(bank2_va + hw_mod.FP_BANK_OFF_FPCR) == 0x0080_0100
    assert hw_fp.read_u64(bank2_va + hw_mod.FP_BANK_OFF_MIGRATED) == 1
    t2_flushed = tf_mod.load_kernel_flat_elem(arena_fp.tasks_va, 2, ks_fp.sched.tasks[2]).value
    assert not t2_flushed.fp_dirty
    assert not sr_mod.is_cpacr_fp_enabled()
    assert hw_fp.sysregs[sr_mod.FPSR] == 0
    assert hw_fp.sysregs[sr_mod.FPCR] == 0

    hw_fp.write_u64(frame_fp_sp + tf_mod.TF_OFF_ESR_EL1, td.EC_FP_ASIMD << 26)
    assert td.el1_trap_dispatch(frame_fp_sp, td.VEC_EL0_A64_SYNC) == 0
    assert sr_mod.is_cpacr_fp_enabled()
    assert sr_mod.write_fpsr_checked(0x0800_0080)
    assert sr_mod.write_fpcr_checked(0x0040_0200)
    hw_fp.write_u64(bank1_va + 0, 0xDEAD_BEEF_CAFE_BABE)
    hw_fp.write_u64(bank1_va + 504, 0xFEED_FACE_1234_5678)
    hw_fp.write_u64(frame_fp_sp + tf_mod.TF_OFF_ESR_EL1, td.EC_SVC_A64 << 26)
    hw_fp.write_u64(frame_fp_sp + 8 * 8, td.SYS_LINUX_EXIT)
    hw_fp.write_u64(frame_fp_sp + 0, 0)
    assert td.el1_trap_dispatch(frame_fp_sp, td.VEC_EL0_A64_SYNC) == 0
    hdr6 = tf_mod.load_kernel_flat(arena_fp.hdr_va, hdr_fp).value
    assert hdr6.fp_scrub_count >= 1
    assert hdr6.fp_pending_zero_hw
    assert not hdr6.fp_owner_valid
    assert not sr_mod.is_cpacr_fp_enabled()
    assert hw_fp.sysregs[sr_mod.FPSR] == 0
    assert hw_fp.sysregs[sr_mod.FPCR] == 0
    assert hw_fp.read_u64(bank1_va + 0) == 0
    assert hw_fp.read_u64(bank1_va + 504) == 0
    assert hw_fp.read_u64(bank1_va + hw_mod.FP_BANK_OFF_FPSR) == 0
    assert hw_fp.read_u64(bank1_va + hw_mod.FP_BANK_OFF_FPCR) == 0
    assert hw_fp.read_u64(bank1_va + hw_mod.FP_BANK_OFF_MIGRATED) == 1
    t1_killed = tf_mod.load_kernel_flat_elem(arena_fp.tasks_va, 1, ks_fp.sched.tasks[1]).value
    assert t1_killed.killed and not t1_killed.fp_dirty

    _ps, _as, ks_snap, cfg_s1, _cfg_s2, _hws = make_el0_env(m)
    ks_snap.hw_mode = True
    f_snap = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_s1, f_snap)
    f_snap.esr_el1 = td.EC_FP_ASIMD << 26
    assert sr_mod.write_cpacr_disable_fp_sve()
    assert td.trap_dispatch_snapshot(f_snap, td.VEC_EL0_A64_SYNC, ks_snap) == td.TrapOutcome.ReturnSameTask
    assert ks_snap.fp_owner_valid and ks_snap.fp_owner_slot == 0
    assert ks_snap.sched.tasks[0].fp_dirty
    assert sr_mod.is_cpacr_fp_enabled()
    ks_snap.fp_banks[0].q_regs[0] = 0xABCD_EF01_2345_6789
    f_snap.esr_el1 = td.EC_SVC_A64 << 26
    f_snap.gprs[8] = td.SYS_LINUX_EXIT
    assert td.trap_dispatch_snapshot(f_snap, td.VEC_EL0_A64_SYNC, ks_snap) == td.TrapOutcome.KilledDomainSwitched
    assert ks_snap.fp_banks[0].q_regs[0] == 0
    assert ks_snap.fp_banks[0].migrated == 1
    assert not ks_snap.sched.tasks[0].fp_dirty
    assert not sr_mod.is_cpacr_fp_enabled()


def test_adversarial_rejections(m):
    tf_mod = m["trap_frame"]
    sr_mod = m["sysreg"]
    slab = m["slab"]
    vmsa = m["vmsa"]
    td = m["trap_dispatch"]
    entry = m["entry"]

    assert tf_mod.TrapFrame.open(0).tag == "None"
    assert tf_mod.TrapFrame.open(0xFFFF_8000_4000_0008).tag == "None"
    assert tf_mod.TrapFrame.open(0x0000_0000_4000_1000).tag == "None"
    assert not sr_mod.write_vbar_el1(0x0000_0000_4008_0800)
    assert not sr_mod.write_vbar_el1(0xFFFF_8000_4008_0400)
    assert not sr_mod.msr_sys_reg(sr_mod.SPSR_EL1, 0x3C5)
    assert not sr_mod.msr_sys_reg(sr_mod.SPSR_EL1, 0x05)
    assert not sr_mod.msr_sys_reg(sr_mod.SPSR_EL1, 0x04)
    assert not sr_mod.msr_sys_reg(sr_mod.SPSR_EL1, 0x80)
    assert not sr_mod.msr_sys_reg(sr_mod.SPSR_EL1, 0x40)
    assert not sr_mod.msr_sys_reg(sr_mod.SPSR_EL1, 0x3C0)
    assert not sr_mod.msr_sys_reg(sr_mod.SPSR_EL1, 0x10)
    assert not sr_mod.msr_sys_reg(sr_mod.ELR_EL1, 0xFFFF_8000_4008_0000)
    assert not sr_mod.msr_sys_reg(sr_mod.ELR_EL1, 0x0040_0002)
    assert not sr_mod.msr_sys_reg(sr_mod.ELR_EL1, 0)
    assert not sr_mod.msr_sys_reg(sr_mod.SP_EL0, 0xFFFF_8000_4008_0000)
    assert not sr_mod.msr_sys_reg(sr_mod.SP_EL0, 0x0040_2008)
    assert not sr_mod.msr_sys_reg(sr_mod.TTBR0_EL1, 0x0001_0000_4100_0123)

    assert vmsa.encode_el0_leaf_pte_flags(0x4100_0000, vmsa.MemAttr.NormalWB, True, True, 1).tag == "None"
    assert vmsa.encode_el0_leaf_pte(0x4100_0000, vmsa.MemAttr.DeviceNGnRnE, vmsa.El0PagePerm.ReadExec, 1).tag == "None"
    assert vmsa.encode_el0_leaf_pte(0x4100_0000, vmsa.MemAttr.NormalWB, vmsa.El0PagePerm.ReadOnly, 0).tag == "None"
    assert vmsa.encode_el0_leaf_pte(0, vmsa.MemAttr.NormalWB, vmsa.El0PagePerm.ReadOnly, 1).tag == "None"
    assert vmsa.encode_el0_leaf_pte(0x4100_0100, vmsa.MemAttr.NormalWB, vmsa.El0PagePerm.ReadOnly, 1).tag == "None"

    rw_pte = vmsa.encode_el0_leaf_pte(0x4100_0000, vmsa.MemAttr.NormalWB, vmsa.El0PagePerm.ReadWrite, 1).value
    assert not vmsa.verify_el0_leaf_pte(rw_pte & (~vmsa.PTE_UXN))
    assert not vmsa.verify_el0_leaf_pte(rw_pte & (~vmsa.PTE_NG))
    assert not vmsa.verify_el0_leaf_pte(rw_pte & (~vmsa.PTE_PXN))
    assert not vmsa.verify_el0_leaf_pte(rw_pte & (~(3 << 6)))
    rx_pte = vmsa.encode_el0_leaf_pte(0x4100_0000, vmsa.MemAttr.NormalWB, vmsa.El0PagePerm.ReadExec, 1).value
    dev_exec_pte = (rx_pte & (~(7 << 2))) | (vmsa.MAIR_IDX_DEVICE_NGNRNE << 2)
    assert not vmsa.verify_el0_leaf_pte(dev_exec_pte), "verify_el0_leaf_pte must reject executable DeviceNGnRnE PTE"
    assert not vmsa.verify_el0_leaf_pte(rx_pte | vmsa.PTE_CONTIGUOUS)
    assert not vmsa.verify_el0_leaf_pte(rx_pte | vmsa.PTE_DBM)
    assert not vmsa.verify_el0_leaf_pte(rx_pte & (~vmsa.PTE_SH_INNER))
    assert not vmsa.verify_el0_leaf_pte(rx_pte | (1 << 55))
    assert not sr_mod.is_valid_ttbr0_el1(0x0000_0000_4100_0000)

    bad_pool = slab.phys_pool_init()
    assert not slab.phys_page_seed(bad_pool, 0xFFFF_8000_4100_0000, 16)
    assert not slab.phys_page_seed(bad_pool, 0x0000_9000_0000_0000, 4)
    assert not slab.phys_page_seed(bad_pool, 0x4100_0100, 16)
    assert not slab.phys_page_seed(bad_pool, 0x4100_0000, 512)
    oob_pool = slab.phys_pool_init()
    assert slab.phys_page_seed(oob_pool, 0x4100_0000, 16)
    assert slab.phys_alloc_page(oob_pool).tag == "None"
    assert not slab.phys_page_bind_va(oob_pool, 0xFFFF_8000_4200_0000)
    assert slab.phys_page_bind_va(oob_pool, 0xFFFF_8000_4100_0000)
    assert not slab.phys_page_bind_va(oob_pool, 0xFFFF_8000_4100_0000)
    assert not slab.phys_free_page(oob_pool, 0x40FF_F000)
    assert not slab.phys_free_page(oob_pool, 0x4101_0000)
    assert not slab.phys_free_page(oob_pool, 0x4100_0004)

    _p_cap, _a_cap, ks_cap, cfg_cap1, _cfg_cap2, _hw_cap = make_el0_env(m)
    cap_mod = m["cap"]
    h_dom2_grant = cap_mod.cspace_insert(ks_cap.cspace, cap_mod.CapKind.Endpoint, 70, cap_mod.RIGHT_WRITE | cap_mod.RIGHT_GRANT, 2).value
    h_dom1_frame = cap_mod.cspace_insert(ks_cap.cspace, cap_mod.CapKind.Frame, 0x4100_0000, cap_mod.RIGHT_WRITE | cap_mod.RIGHT_READ, 1).value
    h_dom1_ep = cap_mod.cspace_insert(ks_cap.cspace, cap_mod.CapKind.Endpoint, 71, cap_mod.RIGHT_WRITE | cap_mod.RIGHT_READ, 1).value
    f_cap = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_cap1, f_cap)
    f_cap.esr_el1 = 0x15 << 26
    f_cap.gprs[8] = td.SYS_CAP_IPC_SEND
    f_cap.gprs[0] = h_dom2_grant.slot
    f_cap.gprs[1] = h_dom2_grant.gen
    f_cap.gprs[2] = 0xDEAD_BEEF
    assert td.trap_dispatch_snapshot(f_cap, td.VEC_EL0_A64_SYNC, ks_cap) == td.TrapOutcome.ReturnSameTask
    assert f_cap.gprs[0] == td.ERR_ACCES
    f_cap.gprs[0] = h_dom1_frame.slot
    f_cap.gprs[1] = h_dom1_frame.gen
    assert td.trap_dispatch_snapshot(f_cap, td.VEC_EL0_A64_SYNC, ks_cap) == td.TrapOutcome.ReturnSameTask
    assert f_cap.gprs[0] == td.ERR_ACCES
    f_cap.gprs[0] = h_dom1_ep.slot | (1 << 32)
    f_cap.gprs[1] = h_dom1_ep.gen
    assert td.trap_dispatch_snapshot(f_cap, td.VEC_EL0_A64_SYNC, ks_cap) == td.TrapOutcome.ReturnSameTask
    assert f_cap.gprs[0] == td.ERR_ACCES
    f_cap.gprs[8] = td.SYS_CAP_IPC_RECV
    f_cap.gprs[0] = h_dom1_ep.slot
    f_cap.gprs[1] = h_dom1_ep.gen
    assert td.trap_dispatch_snapshot(f_cap, td.VEC_EL0_A64_SYNC, ks_cap) == td.TrapOutcome.ReturnSameTask
    assert f_cap.gprs[0] == td.ERR_AGAIN

    _p_y, _a_y, ks_y, cfg_y1, _cfg_y2, _hw_y = make_el0_env(m)
    ks_y.sched.tasks[1].ttbr0_pa = 0
    f_y = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_y1, f_y)
    f_y.esr_el1 = 0x15 << 26
    f_y.gprs[8] = td.SYS_SCHED_YIELD
    assert td.trap_dispatch_snapshot(f_y, td.VEC_EL0_A64_SYNC, ks_y) == td.TrapOutcome.ReturnSameTask
    assert ks_y.sched.active_idx == 0

    _pool, _asid, kstate, cfg1, _cfg2, _hw = make_el0_env(m)
    forged_spsr_frame = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg1, forged_spsr_frame)
    forged_spsr_frame.spsr_el1 = 0x3C5
    forged_spsr_frame.esr_el1 = 0x15 << 26
    forged_spsr_frame.gprs[8] = td.SYS_LINUX_GETPID
    res_spsr = td.trap_dispatch_snapshot(forged_spsr_frame, td.VEC_EL0_A64_SYNC, kstate)
    assert res_spsr == td.TrapOutcome.RejectedForgedContext
    assert forged_spsr_frame.elr_el1 == 0
    assert kstate.svc_count == 0

    _pool2, _asid2, kstate2, cfg1_2, _cfg2_2, _hw2 = make_el0_env(m)
    forged_elr_frame = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg1_2, forged_elr_frame)
    forged_elr_frame.elr_el1 = 0xFFFF_8000_4008_0000
    forged_elr_frame.esr_el1 = 0x15 << 26
    forged_elr_frame.gprs[8] = td.SYS_LINUX_GETPID
    res_elr = td.trap_dispatch_snapshot(forged_elr_frame, td.VEC_EL0_A64_SYNC, kstate2)
    assert res_elr == td.TrapOutcome.RejectedForgedContext
    assert forged_elr_frame.elr_el1 == 0
    assert kstate2.svc_count == 0

    _pool3, _asid3, kstate3, cfg1_3, _cfg2_3, _hw3 = make_el0_env(m)
    bad_ttbr_frame = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg1_3, bad_ttbr_frame)
    kstate3.sched.tasks[0].ttbr0_pa = 0
    bad_ttbr_frame.esr_el1 = 0x15 << 26
    bad_ttbr_frame.gprs[8] = td.SYS_LINUX_GETPID
    res_ttbr = td.trap_dispatch_snapshot(bad_ttbr_frame, td.VEC_EL0_A64_SYNC, kstate3)
    assert res_ttbr == td.TrapOutcome.RejectedForgedContext
    assert not tf_mod.store_kernel_flat(0xFFFF_8000_4120_0000, kstate3)

    _p4, _a4, ks_irq_rt, cfg_rt1, _cfg_rt2, _hw4 = make_el0_env(m)
    arena_rt_va = 0xFFFF_8000_4122_0000
    per_core_rt_va = 0xFFFF_8000_4009_2000
    frame_rt_sp = 0xFFFF_8000_400A_2000
    assert _hw4.bind_per_core_addr(per_core_rt_va)
    _hw4.write_u64(per_core_rt_va + td.PER_CORE_TRAP_STATE_OFF, arena_rt_va)
    arena_rt = td.trap_arena_from_base(arena_rt_va).value
    hdr_spur = td.trap_hdr_init(0x0800_0000, 0x080A_0000, 625000, 10_000_000, False)
    hdr_spur.injected_intid = 1023
    assert tf_mod.store_kernel_flat(arena_rt.hdr_va, hdr_spur)
    assert tf_mod.store_kernel_flat_elem(arena_rt.tasks_va, 0, ks_irq_rt.sched.tasks[0])
    tf_rt = tf_mod.TrapFrame.open(frame_rt_sp).value
    snap_spur = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_rt1, snap_spur)
    snap_spur.spsr_el1 = 0x3C5
    assert tf_mod.TrapFrame.store_snapshot(tf_rt, snap_spur)
    assert td.el1_trap_dispatch(frame_rt_sp, td.VEC_EL0_A64_IRQ) == 6
    assert _hw4.read_u64(frame_rt_sp + 256) == 0

    hdr_nontimer = td.trap_hdr_init(0x0800_0000, 0x080A_0000, 625000, 10_000_000, False)
    hdr_nontimer.injected_intid = 33
    assert tf_mod.store_kernel_flat(arena_rt.hdr_va, hdr_nontimer)
    assert tf_mod.store_kernel_flat_elem(arena_rt.tasks_va, 0, ks_irq_rt.sched.tasks[0])
    snap_nt = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_rt1, snap_nt)
    snap_nt.elr_el1 = 0xFFFF_8000_4008_0000
    assert tf_mod.TrapFrame.store_snapshot(tf_rt, snap_nt)
    assert td.el1_trap_dispatch(frame_rt_sp, td.VEC_EL0_A64_IRQ) == 6
    assert _hw4.read_u64(frame_rt_sp + 256) == 0

    test_fp_neon_adversarial(m)


def test_fp_neon_adversarial(m):
    tf_mod = m["trap_frame"]
    sr_mod = m["sysreg"]
    hw_mod = m["hw_state"]
    sched_mod = m["sched"]
    td = m["trap_dispatch"]
    entry = m["entry"]

    assert not sr_mod.msr_sys_reg(sr_mod.CPACR_EL1, 1 << 20)
    assert not sr_mod.msr_sys_reg(sr_mod.CPACR_EL1, 2 << 20)
    assert not sr_mod.msr_sys_reg(sr_mod.CPACR_EL1, 1 << 16)
    assert not sr_mod.msr_sys_reg(sr_mod.CPACR_EL1, (3 << 20) | (1 << 16))
    assert not sr_mod.msr_sys_reg(sr_mod.CPACR_EL1, (3 << 20) | (3 << 16))

    assert sr_mod.write_cpacr_disable_fp_sve()
    assert not sr_mod.is_cpacr_fp_enabled()
    assert sr_mod.read_fpcr_checked().tag == "None"
    assert not sr_mod.write_fpcr_checked(0)
    assert sr_mod.read_fpsr_checked().tag == "None"
    assert not sr_mod.write_fpsr_checked(0)
    assert sr_mod.mrs_sys_reg(sr_mod.FPCR).tag == "None"
    assert sr_mod.mrs_sys_reg(sr_mod.FPSR).tag == "None"
    assert not sr_mod.msr_sys_reg(sr_mod.FPCR, 0)
    assert not sr_mod.msr_sys_reg(sr_mod.FPSR, 0)

    cpacr_reg = (3 << 14) | (0 << 11) | (1 << 7) | (0 << 3) | 2
    m["hw"].sysregs[cpacr_reg] = (3 << 20) | (1 << 16)
    assert not sr_mod.is_cpacr_fp_enabled()
    assert sr_mod.read_fpcr_checked().tag == "None"
    assert not sr_mod.write_fpsr_checked(0)
    assert sr_mod.write_cpacr_disable_fp_sve()

    assert sr_mod.sanitize_fpcr(0xFFFF_FFFF_FFFF_FFFF) == sr_mod.FPCR_ALLOWED_MASK
    assert sr_mod.sanitize_fpsr(0xFFFF_FFFF_FFFF_FFFF) == sr_mod.FPSR_ALLOWED_MASK

    assert not hw_mod.is_valid_fp_bank_va(0)
    assert not hw_mod.is_valid_fp_bank_va(0xFFFF_8000_4130_0008)
    assert not hw_mod.is_valid_fp_bank_va(0x0000_0000_4130_0000)
    assert not hw_mod.fpsimd_claim_restore_bank(0xFFFF_8000_4130_0008, False)
    assert not hw_mod.scrub_fpsimd_bank_checked(0xFFFF_8000_4130_0008)
    neg_bank_va = 0xFFFF_8000_4131_0000
    assert hw_mod.fp_bank_init_migrated_checked(neg_bank_va)
    assert hw_mod.fpsimd_claim_restore_bank(neg_bank_va, False)
    assert not hw_mod.fpsimd_claim_restore_bank(neg_bank_va, False)

    t_kill = sched_mod.sched_blank_context()
    t_kill.fp_dirty = True
    assert sched_mod.sched_task_kill(t_kill)
    assert not t_kill.fp_dirty

    assert td.is_valid_fp_asimd_iss(0)
    assert td.is_valid_fp_asimd_iss(0x01E0_0000)
    assert not td.is_valid_fp_asimd_iss(0x0010_0000)
    assert not td.is_valid_fp_asimd_iss(1)

    _p_sve, _a_sve, ks_sve, cfg_sve1, _cfg_sve2, hw_sve = make_el0_env(m)
    per_core_sve = 0xFFFF_8000_4009_8000
    arena_sve_va = 0xFFFF_8000_4128_0000
    frame_sve_sp = 0xFFFF_8000_400A_8000
    assert hw_sve.bind_per_core_addr(per_core_sve)
    hw_sve.write_u64(per_core_sve + td.PER_CORE_TRAP_STATE_OFF, arena_sve_va)
    arena_sve = td.trap_arena_from_base(arena_sve_va).value
    hdr_sve = td.trap_hdr_init(0x0800_0000, 0x080A_0000, 625000, 10_000_000, True)
    assert tf_mod.store_kernel_flat(arena_sve.hdr_va, hdr_sve)
    assert tf_mod.store_kernel_flat_elem(arena_sve.tasks_va, 0, ks_sve.sched.tasks[0])
    assert tf_mod.store_kernel_flat_elem(arena_sve.tasks_va, 1, ks_sve.sched.tasks[1])
    tf_sve = tf_mod.TrapFrame.open(frame_sve_sp).value
    snap_sve = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_sve1, snap_sve)
    snap_sve.esr_el1 = td.EC_FP_ASIMD << 26
    assert sr_mod.write_cpacr_disable_fp_sve()
    assert tf_mod.TrapFrame.store_snapshot(tf_sve, snap_sve)
    hw_sve.write_u64(frame_sve_sp + tf_mod.TF_OFF_ESR_EL1, td.EC_FP_ASIMD << 26)
    hw_sve.write_u64(frame_sve_sp + tf_mod.TF_OFF_FAR_EL1, 0)
    assert td.el1_trap_dispatch(frame_sve_sp, td.VEC_EL0_A64_SYNC) == 0
    assert sr_mod.is_cpacr_fp_enabled()
    assert sr_mod.write_fpsr_checked(0x0800_0008)
    b0_sve = td.arena_fp_bank_va(arena_sve, 0).value
    hw_sve.write_u64(b0_sve + 0, 0xCAFE_0000_DEAD_0000)

    hw_sve.write_u64(frame_sve_sp + tf_mod.TF_OFF_ESR_EL1, td.EC_SVE << 26)
    assert td.el1_trap_dispatch(frame_sve_sp, td.VEC_EL0_A64_SYNC) == 0
    hdr_after_sve = tf_mod.load_kernel_flat(arena_sve.hdr_va, hdr_sve).value
    assert hdr_after_sve.last_fault_ec == td.EC_SVE
    assert hdr_after_sve.last_killed_domain == 1
    assert hdr_after_sve.active_idx == 1
    assert not hdr_after_sve.fp_owner_valid
    assert not sr_mod.is_cpacr_fp_enabled()
    assert hw_sve.sysregs[sr_mod.FPSR] == 0
    assert hw_sve.read_u64(b0_sve + 0) == 0
    assert hw_sve.read_u64(b0_sve + hw_mod.FP_BANK_OFF_MIGRATED) == 1

    _p_sn, _a_sn, ks_sn, cfg_sn1, _cfg_sn2, hw_sn = make_el0_env(m)
    ks_sn.hw_mode = True
    snap_sn = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_sn1, snap_sn)
    snap_sn.esr_el1 = (td.EC_FP_ASIMD << 26) | 0x0010_0000
    assert sr_mod.write_cpacr_disable_fp_sve()
    assert td.trap_dispatch_snapshot(snap_sn, td.VEC_EL0_A64_SYNC, ks_sn) == td.TrapOutcome.RejectedForgedContext
    assert snap_sn.elr_el1 == 0
    assert not sr_mod.is_cpacr_fp_enabled()

    _p_sn2, _a_sn2, ks_sn2, cfg_sn2_1, _cfg_sn2_2, _hw_sn2 = make_el0_env(m)
    ks_sn2.hw_mode = True
    ks_sn2.fp_banks[0].migrated = 0
    snap_sn2 = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_sn2_1, snap_sn2)
    snap_sn2.esr_el1 = td.EC_FP_ASIMD << 26
    assert sr_mod.write_cpacr_disable_fp_sve()
    assert td.trap_dispatch_snapshot(snap_sn2, td.VEC_EL0_A64_SYNC, ks_sn2) == td.TrapOutcome.RejectedForgedContext
    assert snap_sn2.elr_el1 == 0
    assert not sr_mod.is_cpacr_fp_enabled()

    hdr_sve_nhw = td.trap_hdr_init(0x0800_0000, 0x080A_0000, 625000, 10_000_000, False)
    hdr_sve_nhw.fp_banks_initialized = True
    assert tf_mod.store_kernel_flat(arena_sve.hdr_va, hdr_sve_nhw)
    assert tf_mod.store_kernel_flat_elem(arena_sve.tasks_va, 1, ks_sve.sched.tasks[1])
    snap_iss_bad = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(_cfg_sve2, snap_iss_bad)
    assert tf_mod.TrapFrame.store_snapshot(tf_sve, snap_iss_bad)
    hw_sve.write_u64(frame_sve_sp + tf_mod.TF_OFF_ESR_EL1, (td.EC_FP_ASIMD << 26) | 0x0010_0000)
    assert td.el1_trap_dispatch(frame_sve_sp, td.VEC_EL0_A64_SYNC) == 6
    assert hw_sve.read_u64(frame_sve_sp + tf_mod.TF_OFF_ELR_EL1) == 0
    assert not sr_mod.is_cpacr_fp_enabled()

    _p_um, _a_um, ks_um, cfg_um1, _cfg_um2, hw_um = make_el0_env(m)
    per_core_um = 0xFFFF_8000_4009_A000
    arena_um_va = 0xFFFF_8000_412A_0000
    frame_um_sp = 0xFFFF_8000_400A_A000
    assert hw_um.bind_per_core_addr(per_core_um)
    hw_um.write_u64(per_core_um + td.PER_CORE_TRAP_STATE_OFF, arena_um_va)
    arena_um = td.trap_arena_from_base(arena_um_va).value
    assert td.trap_arena_init_fpsimd_banks(arena_um)
    hdr_um = td.trap_hdr_init(0x0800_0000, 0x080A_0000, 625000, 10_000_000, False)
    hdr_um.fp_banks_initialized = True
    assert tf_mod.store_kernel_flat(arena_um.hdr_va, hdr_um)
    assert tf_mod.store_kernel_flat_elem(arena_um.tasks_va, 0, ks_um.sched.tasks[0])
    b0_um = td.arena_fp_bank_va(arena_um, 0).value
    hw_um.write_u64(b0_um + hw_mod.FP_BANK_OFF_MIGRATED, 0)
    tf_um = tf_mod.TrapFrame.open(frame_um_sp).value
    snap_um = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_um1, snap_um)
    snap_um.esr_el1 = td.EC_FP_ASIMD << 26
    assert sr_mod.write_cpacr_disable_fp_sve()
    assert tf_mod.TrapFrame.store_snapshot(tf_um, snap_um)
    hw_um.write_u64(frame_um_sp + tf_mod.TF_OFF_ESR_EL1, td.EC_FP_ASIMD << 26)
    hw_um.write_u64(frame_um_sp + tf_mod.TF_OFF_FAR_EL1, 0)
    assert td.el1_trap_dispatch(frame_um_sp, td.VEC_EL0_A64_SYNC) == 6
    assert not sr_mod.is_cpacr_fp_enabled()
    assert hw_um.read_u64(frame_um_sp + tf_mod.TF_OFF_ELR_EL1) == 0

    _p_fg, _a_fg, ks_fg, cfg_fg1, _cfg_fg2, hw_fg = make_el0_env(m)
    per_core_fg = 0xFFFF_8000_4009_C000
    arena_fg_va = 0xFFFF_8000_412C_0000
    frame_fg_sp = 0xFFFF_8000_400A_C000
    assert hw_fg.bind_per_core_addr(per_core_fg)
    hw_fg.write_u64(per_core_fg + td.PER_CORE_TRAP_STATE_OFF, arena_fg_va)
    arena_fg = td.trap_arena_from_base(arena_fg_va).value
    hdr_fg = td.trap_hdr_init(0x0800_0000, 0x080A_0000, 625000, 10_000_000, False)
    assert tf_mod.store_kernel_flat(arena_fg.hdr_va, hdr_fg)
    assert tf_mod.store_kernel_flat_elem(arena_fg.tasks_va, 0, ks_fg.sched.tasks[0])
    tf_fg = tf_mod.TrapFrame.open(frame_fg_sp).value
    snap_fg = tf_mod.blank_snapshot()
    assert entry.prepare_el0_frame(cfg_fg1, snap_fg)
    snap_fg.spsr_el1 = 0x3C5
    snap_fg.esr_el1 = td.EC_FP_ASIMD << 26
    assert sr_mod.write_cpacr_disable_fp_sve()
    assert tf_mod.TrapFrame.store_snapshot(tf_fg, snap_fg)
    hw_fg.write_u64(frame_fg_sp + tf_mod.TF_OFF_ESR_EL1, td.EC_FP_ASIMD << 26)
    hw_fg.write_u64(frame_fg_sp + tf_mod.TF_OFF_FAR_EL1, 0)
    assert td.el1_trap_dispatch(frame_fg_sp, td.VEC_EL0_A64_SYNC) == 6
    assert hw_fg.read_u64(frame_fg_sp + tf_mod.TF_OFF_ELR_EL1) == 0
    assert not sr_mod.is_cpacr_fp_enabled()
    hdr_fg_after = tf_mod.load_kernel_flat(arena_fg.hdr_va, hdr_fg).value
    assert hdr_fg_after.fp_trap_count == 0


def assert_mutant_killed(mod_key, target, replacement, label):
    path_map = {
        "trap_frame": TRAP_FRAME_STV,
        "sysreg": SYSREG_STV,
        "hw_state": HW_STATE_STV,
        "slab": SLAB_STV,
        "vmsa": VMSA_STV,
        "sched": SCHED_STV,
        "cap": CAP_STV,
        "broker": BROKER_STV,
        "trap_dispatch": TRAP_DISPATCH_STV,
        "entry": ENTRY_STV,
    }
    orig = path_map[mod_key].read_text(encoding="utf-8")
    assert target in orig, f"Mutant target missing in {mod_key} for {label}: {target!r}"
    mutated = orig.replace(target, replacement, 1)
    m = load_kernel_system({mod_key: mutated})
    killed = False
    try:
        test_golden_behaviors(m)
        test_adversarial_rejections(m)
    except AssertionError:
        killed = True
    assert killed, f"SURVIVING MUTANT: {label}"


def run_mutants():
    mutants = [
        (
            "trap_frame",
            "if frame_sp < TRAP_KERNEL_VA_MIN {",
            "if false {",
            "M1_bypass_trap_frame_kernel_va_check",
        ),
        (
            "trap_frame",
            "if frame_sp == 0usize || (frame_sp & 15usize) != 0usize {",
            "if frame_sp == 0usize {",
            "M2_bypass_trap_frame_16b_align",
        ),
        (
            "sysreg",
            "return (val & 0xFu64) == 0u64 && (val & 0x3C0u64) == 0u64 && (val & ~0xF000_0000u64) == 0u64;",
            "return true;",
            "M3_bypass_spsr_el0_check",
        ),
        (
            "sysreg",
            "return val != 0u64 && val < 0x0001_0000_0000_0000u64 && (val & 3u64) == 0u64;",
            "return val != 0u64;",
            "M4_bypass_elr_user_va_bound",
        ),
        (
            "vmsa",
            "desc = desc | PTE_NG;",
            "desc = desc;",
            "M5_drop_pte_ng_isolation",
        ),
        (
            "vmsa",
            "let desc = encode_leaf_pte(pa, attr, ap, uxn, true);",
            "let desc = encode_leaf_pte(pa, attr, ap, uxn, false);",
            "M6_drop_pte_pxn_el1_exec_guard",
        ),
        (
            "vmsa",
            "if write && exec {",
            "if false {",
            "M7_allow_wx_el0_leaf_pte",
        ),
        (
            "slab",
            "if (pool.allocated_bits[word] & bit) == 0u64 {\n        return false;\n    }",
            "if false {\n        return false;\n    }",
            "M8_allow_phys_page_double_free",
        ),
        (
            "slab",
            "    if !hw_state.scrub_raw_range_checked(pool.va_base + off, 0usize, PAGE_BYTES) {\n        return false;\n    }\n    pool.allocated_bits[word] = pool.allocated_bits[word] & (~bit);",
            "    if false {\n        return false;\n    }\n    pool.allocated_bits[word] = pool.allocated_bits[word] & (~bit);",
            "M9_skip_zero_on_free_scrub",
        ),
        (
            "trap_dispatch",
            "if !sched.sched_load_trap_frame(next_ctx, frame) {",
            "if false {",
            "M10_skip_inplace_frame_overwrite",
        ),
        (
            "trap_dispatch",
            "let _ = sched.sched_kill_domain(&mut state.sched, dom);",
            "let _ = dom;",
            "M11_skip_el0_fault_domain_kill",
        ),
        (
            "trap_dispatch",
            "        gic.eoi_irq(intid);",
            "        let _ = intid;",
            "M12_skip_gicv3_eoi_irq",
        ),
        (
            "trap_dispatch",
            "        if intid == INTID_NS_PHYS_TIMER {\n            let _ = sysreg.write_cntp_tval_el0(timer_reload_ticks);",
            "        if intid == INTID_NS_PHYS_TIMER {\n            let _ = timer_reload_ticks;",
            "M13_skip_timer_rearm",
        ),
        (
            "trap_dispatch",
            "if !sanitize_el0_return_frame(frame, state) {",
            "if false {",
            "M14_skip_svc_sanitize_el0_frame",
        ),
        (
            "vmsa",
            "    if attr_idx == MAIR_IDX_DEVICE_NGNRNE {\n        if (desc & PTE_UXN) == 0u64 || (desc & PTE_PXN) == 0u64 {\n            return false;\n        }",
            "    if attr_idx == MAIR_IDX_DEVICE_NGNRNE {\n        if false {\n            return false;\n        }",
            "M15_allow_dev_exec_pte",
        ),
        (
            "trap_dispatch",
            "    frame.gprs[0] = ERR_NOSYS;\n    return TrapOutcome.ReturnSameTask;\n}\n\nfn handle_irq(",
            "    frame.gprs[0] = 0u64;\n    return TrapOutcome.ReturnSameTask;\n}\n\nfn handle_irq(",
            "M16_return_zero_for_unimplemented_linux_syscall",
        ),
        (
            "trap_dispatch",
            "                state.sched.tasks[cur].runnable = false;",
            "                state.sched.tasks[cur].runnable = true;",
            "M17_skip_futex_wait_block",
        ),
        (
            "trap_dispatch",
            "                    state.sched.tasks[j].runnable = true;",
            "                    state.sched.tasks[j].runnable = false;",
            "M18_skip_futex_wake_runnable",
        ),
        (
            "trap_frame",
            "pub const MAX_KERNEL_FLAT_ELEM_BYTES: usize = 1024usize;",
            "pub const MAX_KERNEL_FLAT_ELEM_BYTES: usize = 65536usize;",
            "M19_bypass_max_kernel_flat_elem_1024_guard",
        ),
        (
            "trap_dispatch",
            "return enforce_sanitized_arena_outcome(res, frame, arena, hdr, 0u32);",
            "return res;",
            "M20_skip_arena_irq_sanitize_outcome",
        ),
        (
            "trap_dispatch",
            "fn is_endpoint_cap(entry: &cap.CapEntry) -> bool {\n    return match entry.kind {\n        cap.CapKind.Endpoint => true,\n        _ => false,\n    };\n}",
            "fn is_endpoint_cap(entry: &cap.CapEntry) -> bool {\n    return match entry.kind {\n        _ => true,\n    };\n}",
            "M21_skip_ipc_endpoint_cap_kind_check",
        ),
        (
            "trap_dispatch",
            "        if intid == INTID_NS_PHYS_TIMER {\n            let _ = sysreg.write_cntp_tval_el0(timer_reload_ticks);\n        } else if intid == INTID_VIRT_TIMER {\n            let _ = sysreg.write_cntv_tval_el0(timer_reload_ticks);",
            "        if intid == INTID_NS_PHYS_TIMER {\n            let _ = sysreg.write_cntp_tval_el0(timer_reload_ticks);\n        } else if intid == INTID_VIRT_TIMER {\n            let _ = timer_reload_ticks;",
            "M22_skip_virtual_timer_cntv_tval_rearm",
        ),
        (
            "trap_dispatch",
            "        let _ = hw_state.clear_fp_sve_cross_domain();",
            "        let _ = from_domain;",
            "M23_skip_cross_domain_fp_sve_clear",
        ),
        (
            "slab",
            "pub const PHYS_RAM_MAX_PA: usize = 0x0000_8000_0000_0000usize;",
            "pub const PHYS_RAM_MAX_PA: usize = 0xFFFF_FFFF_FFFF_F000usize;",
            "M24_allow_phys_page_seed_va_wrap",
        ),
        (
            "vmsa",
            "if (desc & PTE_RES0_MASK) != 0u64 || (desc & PTE_CONTIGUOUS) != 0u64 || (desc & PTE_DBM) != 0u64 {",
            "if false {",
            "M25_allow_contiguous_dbm_res0_pte",
        ),
        (
            "sysreg",
            "    let asid = (val >> 48) & 0xFFFFu64;\n    let pa = val & 0x0000_ffff_ffff_ffffu64;\n    return asid != 0u64 && pa != 0u64 && (pa & 0xfffu64) == 0u64;",
            "    let pa = val & 0x0000_ffff_ffff_ffffu64;\n    return pa != 0u64 && (pa & 0xfffu64) == 0u64;",
            "M26_allow_asid_zero_in_ttbr0",
        ),
        (
            "vmsa",
            "    if alloc.generation >= 0xFFFF_FFFF_FFFF_FFFFu64 {\n        alloc.generation = 1u64;\n    } else {\n        alloc.generation = alloc.generation + 1u64;\n    }",
            "    alloc.generation = 0u64;",
            "M27_wrap_asid_generation_to_zero",
        ),
        (
            "broker",
            "    if domain_id == 0u32 || key.obj_gen == 0u32 || (key.byte_offset & 3u64) != 0u64 {",
            "    if domain_id == 0u32 {",
            "M28_allow_unaligned_or_zero_gen_futex_wait",
        ),
        (
            "trap_dispatch",
            "                Result.Err(_) => {\n                    return (Option.None, false, true);\n                }",
            "                Result.Err(_) => {}",
            "M29_discard_mask_spi_error_in_trap",
        ),
        (
            "sysreg",
            "        if fpen != 0u64 && fpen != CPACR_FPEN_EL0_EL1 {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
            "M30_allow_cpacr_el1_only_fpen_01",
        ),
        (
            "sysreg",
            "        if (val & CPACR_ZEN_MASK) != 0u64 {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
            "M31_allow_cpacr_sve_zen_nonzero",
        ),
        (
            "sysreg",
            "    if (REG == FPCR || REG == FPSR) && !is_cpacr_fp_enabled() {\n        return Option.None;\n    }",
            "    if false {\n        return Option.None;\n    }",
            "M32_bypass_fpcr_fpsr_cpacr_gate",
        ),
        (
            "sysreg",
            "pub fn write_fpcr_checked(val: u64) -> bool {\n    if !is_cpacr_fp_enabled() {\n        return false;\n    }",
            "pub fn write_fpcr_checked(val: u64) -> bool {\n    if false {\n        return false;\n    }",
            "M33_bypass_write_fpcr_cpacr_gate",
        ),
        (
            "sysreg",
            "pub fn sanitize_fpcr(val: u64) -> u64 {\n    return val & FPCR_ALLOWED_MASK;\n}",
            "pub fn sanitize_fpcr(val: u64) -> u64 {\n    return val;\n}",
            "M34_drop_fpcr_res0_mask",
        ),
        (
            "sysreg",
            "pub fn sanitize_fpsr(val: u64) -> u64 {\n    return val & FPSR_ALLOWED_MASK;\n}",
            "pub fn sanitize_fpsr(val: u64) -> u64 {\n    return val;\n}",
            "M35_drop_fpsr_res0_mask",
        ),
        (
            "hw_state",
            "    let obs = unsafe(\"acquire load checking FpSimdBank migrated flag\") intrinsics.raw_ldar_u64(mig_addr);\n    if obs != 1u64 {\n        return false;\n    }\n    barriers.dmb_ishld();\n    let prev = unsafe(\"acqrel CAS claiming exclusive FpSimdBank ownership\") intrinsics.raw_lse_cas_acqrel_u64(mig_addr, 1u64, 0u64);\n    if prev != 1u64 {\n        return false;\n    }",
            "    let _ = mig_addr;",
            "M36_allow_unmigrated_bank_claim",
        ),
        (
            "hw_state",
            "        if !sysreg.is_cpacr_fp_enabled() {\n            if !sysreg.write_cpacr_enable_fp_asimd() {\n                return false;\n            }\n        }",
            "        if false {\n            return false;\n        }",
            "M37_skip_release_reenable_before_fpsr_read",
        ),
        (
            "hw_state",
            "pub fn scrub_fpsimd_bank_checked(bank_va: usize) -> bool {\n    if !is_valid_fp_bank_va(bank_va) {\n        return false;\n    }\n    if !scrub_raw_range_checked(bank_va, 0usize, FP_SIMD_REG_BYTES) {",
            "pub fn scrub_fpsimd_bank_checked(bank_va: usize) -> bool {\n    if !is_valid_fp_bank_va(bank_va) {\n        return false;\n    }\n    if false {",
            "M38_skip_fpsimd_bank_scrub_on_kill",
        ),
        (
            "trap_dispatch",
            "    if cross_domain {\n        if hdr.hw_mode {\n            let _ = hw_state.zero_hw_fpsr_fpcr();\n        }\n        hdr.fp_pending_zero_hw = true;",
            "    if cross_domain {\n        if hdr.hw_mode {\n            let _ = from_domain;\n        }\n        hdr.fp_pending_zero_hw = true;",
            "M39_skip_zero_hw_fpsr_fpcr_cross_domain",
        ),
        (
            "trap_dispatch",
            "    if cross_domain && hdr.fp_owner_valid {\n        let owner_slot = hdr.fp_owner_slot;",
            "    if false && hdr.fp_owner_valid {\n        let owner_slot = hdr.fp_owner_slot;",
            "M40_skip_cross_domain_owner_flush",
        ),
        (
            "trap_dispatch",
            "    } else if hw_mode {\n        if next_is_fp_owner {\n            let _ = sysreg.write_cpacr_enable_fp_asimd();\n        } else {\n            let _ = sysreg.write_cpacr_disable_fp_sve();\n        }\n    }",
            "    } else if hw_mode {\n        if next_is_fp_owner {\n            let _ = sysreg.write_cpacr_enable_fp_asimd();\n        }\n    }",
            "M41_skip_intra_domain_lazy_fp_disable",
        ),
        (
            "trap_dispatch",
            "pub fn is_valid_fp_asimd_iss(iss: u32) -> bool {\n    return (iss == 0u32) || (iss == 0x01E0_0000u32);\n}",
            "pub fn is_valid_fp_asimd_iss(iss: u32) -> bool {\n    return true;\n}",
            "M42_allow_forged_fp_asimd_iss",
        ),
        (
            "trap_dispatch",
            "        if ec == EC_SVE {\n            return kill_arena_domain_and_switch(frame, arena, hdr, EC_SVE);\n        }",
            "        if ec == EC_SVE {\n            return TrapOutcome.ReturnSameTask;\n        }",
            "M43_skip_ec_sve_domain_kill",
        ),
        (
            "trap_dispatch",
            "    hdr.fp_trap_count = hdr.fp_trap_count +% 1u64;\n    return TrapOutcome.ReturnSameTask;\n}",
            "    hdr.fp_trap_count = hdr.fp_trap_count +% 1u64;\n    frame.elr_el1 = frame.elr_el1 +% 4u64;\n    return TrapOutcome.ReturnSameTask;\n}",
            "M44_corrupt_elr_on_fp_asimd_retry",
        ),
        (
            "sched",
            "    t.killed = true;\n    t.runnable = false;\n    t.fp_dirty = false;",
            "    t.killed = true;\n    t.runnable = false;",
            "M45_skip_sched_task_kill_clear_fp_dirty",
        ),
        (
            "trap_dispatch",
            "    if owner_killed {\n        if hdr.hw_mode {\n            let _ = hw_state.zero_hw_fpsr_fpcr();\n            let _ = hw_state.clear_fp_sve_cross_domain();\n        }\n        hdr.fp_pending_zero_hw = true;",
            "    if false {\n        if hdr.hw_mode {\n            let _ = hw_state.zero_hw_fpsr_fpcr();\n            let _ = hw_state.clear_fp_sve_cross_domain();\n        }\n        hdr.fp_pending_zero_hw = true;",
            "M46_skip_owner_kill_hw_zero",
        ),
    ]
    for mod_key, target, repl, label in mutants:
        assert_mutant_killed(mod_key, target, repl, label)
    return len(mutants)


def main():
    check_hygiene_and_vectors_abi()
    clean = load_kernel_system()
    test_golden_behaviors(clean)
    test_adversarial_rejections(clean)
    assert clean["hw"].wfi_calls == 0
    killed = run_mutants()
    print(f"verify_el0_trap_mutants: golden=PASS adversarial=PASS mutants_killed={killed}/{killed} PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
