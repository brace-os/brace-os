import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RING_PROTO_STV = ROOT / "ui" / "brace_ui" / "src" / "ring_proto.stv"
WAYLAND_WIRE_STV = ROOT / "ui" / "brace_ui" / "src" / "wayland_wire.stv"
COMPOSITOR_STV = ROOT / "ui" / "brace_ui" / "src" / "compositor.stv"
GFX2D_STV = ROOT / "ui" / "gfx2d" / "src" / "lib.stv"
ICONS_STV = ROOT / "ui" / "icons" / "src" / "lib.stv"
RAMFB_STV = ROOT / "mobile" / "ramfb" / "src" / "lib.stv"
VIRTIO_INPUT_STV = ROOT / "mobile" / "virtio_input" / "src" / "lib.stv"
BRACE_SHELL_STV = ROOT / "shell" / "brace_shell" / "src" / "lib.stv"
WL_SHM_STV = ROOT / "shell" / "brace_shell" / "src" / "wl_shm.stv"
COMPOSITOR_BLIT_STV = ROOT / "shell" / "brace_shell" / "src" / "compositor_blit.stv"
SECURE_HUD_STV = ROOT / "ux" / "secure_hud" / "src" / "lib.stv"
SHELL_NAV_STV = ROOT / "ux" / "shell_nav" / "src" / "lib.stv"

MASK8 = 0xFF
MASK16 = 0xFFFF
MASK32 = 0xFFFFFFFF
MASK64 = 0xFFFFFFFFFFFFFFFF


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


class StvRef:
    __slots__ = ("getter", "setter")

    def __init__(self, getter, setter):
        self.getter = getter
        self.setter = setter

    def get(self):
        return self.getter()

    def set(self, v):
        self.setter(v)


class StvSlice:
    __slots__ = ("buf", "off", "length")

    def __init__(self, buf, off, length):
        if isinstance(buf, StvSlice):
            self.buf = buf.buf
            self.off = buf.off + off
            self.length = length
        else:
            self.buf = buf
            self.off = off
            self.length = length

    def __len__(self):
        return self.length

    def __getitem__(self, idx):
        if isinstance(idx, slice):
            start = 0 if idx.start is None else idx.start
            stop = self.length if idx.stop is None else idx.stop
            return StvSlice(self.buf, self.off + start, max(0, stop - start))
        if idx < 0 or idx >= self.length:
            raise IndexError(idx)
        return self.buf[self.off + idx]

    def __setitem__(self, idx, val):
        if idx < 0 or idx >= self.length:
            raise IndexError(idx)
        self.buf[self.off + idx] = val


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
    def __init__(self, name, payload_tags=None):
        self.name = name
        self.payload_tags = set(payload_tags or ())

    def __getattr__(self, tag):
        if (self.name == "Option" and tag == "Some") or (self.name == "Result" and tag in ("Ok", "Err")) or tag in self.payload_tags:
            return lambda val=None: StvVariant(self.name, tag, val)
        return StvVariant(self.name, tag, None)


class StvTryErr(Exception):
    def __init__(self, err):
        self.err = err


def clone_val(v):
    t = type(v)
    if t is int or t is bool or v is None or t is StvVariant:
        return v
    if t is StvSlice:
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
    ("OP3", r"as%|>>%|<<%|<<|>>|::|==|!=|<=|>=|&&|\|\||=>|->|\.\.|\+%|\+\||-%|-\||\*%|\*\||\.\{"),
    ("IDENT", r"[A-Za-z_][A-Za-z0-9_]*"),
    ("OP1", r"[{}()\[\],;:.=+\-*&/%|^~!<>?]"),
]
TOKEN_RE = re.compile("|".join(f"(?P<{name}>{pat})" for name, pat in TOKEN_SPEC))


def tokenize(src):
    tokens = []
    pos = 0
    n = len(src)
    while pos < n:
        m = TOKEN_RE.match(src, pos)
        if not m:
            raise SyntaxError(f"Unexpected char at {pos}: {src[pos:pos + 24]!r}")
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
            raise SyntaxError(f"Expected {val!r}, got {t!r} near {self.toks[max(0, self.i - 4):self.i + 4]}")
        return t

    def parse_type(self):
        parts = []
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

    def skip_paren_group(self):
        self.expect("(")
        depth = 1
        while depth > 0:
            t = self.next()[1]
            if t == "(":
                depth += 1
            elif t == ")":
                depth -= 1

    def parse_module(self):
        imports = []
        consts = {}
        fns = {}
        structs = {}
        enums = {}
        while self.peek()[0] != "EOF":
            if self.peek()[1] == "import":
                self.next()
                path = [self.next()[1]]
                while self.match("."):
                    path.append(self.next()[1])
                self.expect(";")
                imports.append(path)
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
                if self.match("<"):
                    depth = 1
                    while depth > 0:
                        t = self.next()[1]
                        if t == "<":
                            depth += 1
                        elif t == ">":
                            depth -= 1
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
                self.expect("{")
                payload_tags = []
                while not self.match("}"):
                    vname = self.next()[1]
                    if self.peek()[1] == "(":
                        self.skip_paren_group()
                        payload_tags.append(vname)
                    self.match(",")
                enums[ename] = payload_tags
            elif kw in ("impl", "extern"):
                if kw == "extern":
                    while self.peek()[1] not in ("{", ";"):
                        self.next()
                    if self.match(";"):
                        continue
                else:
                    while self.peek()[1] != "{":
                        self.next()
                self.next()
                depth = 1
                while depth > 0:
                    t = self.next()[1]
                    if t in ("{", ".{"):
                        depth += 1
                    elif t == "}":
                        depth -= 1
            elif kw == "unsafe":
                self.next()
                if self.peek()[1] == "(":
                    self.skip_paren_group()
                continue
            elif kw == "fn":
                self.next()
                name = self.next()[1]
                if self.match("<"):
                    depth = 1
                    while depth > 0:
                        t = self.next()[1]
                        if t == "<":
                            depth += 1
                        elif t == ">":
                            depth -= 1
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
                while self.peek()[1] in ("without", "requires", "ensures"):
                    self.next()
                    if self.peek()[1] == "(":
                        self.skip_paren_group()
                body = self.parse_block()
                fns[name] = (params, ret_ty, body, pub)
            else:
                self.next()
        return imports, consts, fns, structs, enums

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
            is_let_else = False
            k_scan = 0
            while k_scan < 10:
                tk = self.peek(k_scan)[1]
                if tk == "=":
                    break
                if tk == ".":
                    if self.peek(k_scan + 1)[1] in ("Some", "Ok", "Err"):
                        is_let_else = True
                        break
                k_scan += 1
            if is_let_else:
                parts = [self.next()[1]]
                while self.match("."):
                    parts.append(self.next()[1])
                pat_var = parts[-1]
                pat_enum = parts[-2]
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
        if kw == "break":
            self.next()
            self.expect(";")
            return ("break",)
        if kw == "continue":
            self.next()
            self.expect(";")
            return ("continue",)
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
                self.skip_paren_group()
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
        parts = [self.next()[1]]
        if parts[0] == "_":
            return ("wild",)
        while self.match("."):
            parts.append(self.next()[1])
        if len(parts) >= 2:
            var = parts[-1]
            ename = parts[-2]
            bind = None
            if self.match("::"):
                if self.match("<"):
                    depth = 1
                    while depth > 0:
                        t = self.next()[1]
                        if t == "<":
                            depth += 1
                        elif t == ">":
                            depth -= 1
            elif self.match("("):
                if self.match(")"):
                    bind = None
                elif self.peek()[1] == "(" and self.peek(1)[1] == ")":
                    self.next()
                    self.next()
                    self.expect(")")
                    bind = None
                else:
                    bind = self.next()[1]
                    self.expect(")")
            return ("variant", ename, var, bind)
        return ("ident", parts[0])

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
        while self.peek()[1] in ("<<", ">>", ">>%", "<<%"):
            op = self.next()[1]
            e = ("bin", op, e, self.parse_add())
        return e

    def parse_add(self):
        e = self.parse_mul()
        while self.peek()[1] in ("+", "-", "+%", "-%", "+|", "-|"):
            op = self.next()[1]
            e = ("bin", op, e, self.parse_mul())
        return e

    def parse_mul(self):
        e = self.parse_cast()
        while self.peek()[1] in ("*", "/", "%", "*%", "*|"):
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
            if self.match("::"):
                if self.match("<"):
                    depth = 1
                    while depth > 0:
                        t = self.next()[1]
                        if t == "<":
                            depth += 1
                        elif t == ">":
                            depth -= 1
            elif self.match("("):
                args = []
                while not self.match(")"):
                    args.append(self.parse_expr())
                    self.match(",")
                e = ("call", e, args)
            elif self.match("?"):
                e = ("try", e)
            elif self.match("["):
                idx = self.parse_expr()
                if self.match(".."):
                    end = self.parse_expr()
                    self.expect("]")
                    e = ("slice", e, idx, end)
                else:
                    self.expect("]")
                    e = ("index", e, idx)
            elif self.match(".{"):
                fields = []
                while not self.match("}"):
                    fname = self.next()[1]
                    self.expect(":")
                    fexpr = self.parse_expr()
                    fields.append((fname, fexpr))
                    self.match(",")
                e = ("struct_expr", e, fields)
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
        raise SyntaxError(f"Unexpected token {(kind, val)!r} near {self.toks[max(0, self.i - 4):self.i + 4]}")


class ModuleNs(dict):
    def __getattr__(self, name):
        return self[name]


class CompiledStvModule:
    def __init__(self, src, imported_mods=None):
        toks = tokenize(src)
        self.imports, self.const_defs, self.fns, self.structs, self.enum_defs = Parser(toks).parse_module()
        self.enums = {
            "Option": StvEnum("Option", ("Some",)),
            "Result": StvEnum("Result", ("Ok", "Err")),
        }
        for ename, ptags in self.enum_defs.items():
            self.enums[ename] = StvEnum(ename, ptags)
        self.mod_ns = ModuleNs()
        self.ns = {
            "u8": u8, "u16": u16, "u32": u32, "u64": u64, "usize": usize,
            "i32": i32, "i64": i64,
            "stv_div": stv_div, "stv_mod": stv_mod,
            "cast_val": cast_val, "clone_val": clone_val,
            "StvRef": StvRef, "StvSlice": StvSlice, "StvStruct": StvStruct, "StvVariant": StvVariant,
            "StvTryErr": StvTryErr,
            "barriers": type("B", (), {
                "compiler_fence": staticmethod(lambda: None),
                "dsb_ish": staticmethod(lambda: None),
                "dmb_ishst": staticmethod(lambda: None),
                "DEFAULT_CACHE_LINE": 64,
            })(),
            "__set_ref": self._set_ref,
            "__set_idx": self._set_idx,
            "__set_fld": self._set_fld,
            "__get_ref": self._get_ref,
            "__res": self._res,
            "__mkref_idx": self._mkref_idx,
            "__mkref_fld": self._mkref_fld,
            "__mkref_slice": self._mkref_slice,
            "__match_var": self._match_var,
            "__try_unwrap": self._try_unwrap,
        }
        self.ns.update(self.enums)
        if imported_mods:
            for alias, mod_obj in imported_mods.items():
                self.ns[alias] = mod_obj.mod_ns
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
            self.mod_ns[cname] = self.ns[cname]
        for fname in self.fns:
            self.mod_ns[fname] = self.ns[fname]
        for ename, eobj in self.enums.items():
            self.mod_ns[ename] = eobj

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
    def _mkref_slice(seq, start, end):
        s = CompiledStvModule._res(seq)
        return StvSlice(s, start, max(0, end - start))

    @staticmethod
    def _match_var(sv, ename, tag):
        return type(sv) is StvVariant and sv.enum_name == ename and sv.tag == tag

    @staticmethod
    def _try_unwrap(val):
        if type(val) is StvVariant:
            if val.enum_name == "Result" and val.tag == "Err":
                raise StvTryErr(val)
            if val.enum_name == "Option" and val.tag == "None":
                raise StvTryErr(val)
            return val.value
        return val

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
        if ty == "u64" or ty == "usize":
            return f"(({code}) & 18446744073709551615)"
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
        out = [f"def {fname}({', '.join(pnames)}):", "    try:"]
        self._tmp_id = 0
        self._emit_block(body, env, out, 2)
        if len(out) == 2:
            out.append("        pass")
        out.append("    except StvTryErr as _try_e:")
        out.append("        return _try_e.err")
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
            return f"__mkref_slice({self._emit_expr(expr[1], env)}, {self._emit_expr(expr[2], env)}, {self._emit_expr(expr[3], env)})"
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
        if k == "struct_expr":
            _, _lhs, flds = expr
            inner = ", ".join(f"{fn!r}: clone_val({self._emit_expr(fe, env)})" for fn, fe in flds)
            return "StvStruct({" + inner + "})"
        if k == "ref":
            return self._emit_ref(expr[2], env)
        if k == "deref":
            return f"__get_ref({self._emit_expr(expr[1], env)})"
        if k == "try":
            return f"__try_unwrap({self._emit_expr(expr[1], env)})"
        if k == "index":
            return f"__res({self._emit_expr(expr[1], env)})[{self._emit_expr(expr[2], env)}]"
        if k == "slice":
            return f"__mkref_slice({self._emit_expr(expr[1], env)}, {self._emit_expr(expr[2], env)}, {self._emit_expr(expr[3], env)})"
        if k == "field":
            obj_e, fld = expr[1], expr[2]
            if obj_e[0] == "var" and obj_e[1] in self.enums:
                if fld == "None":
                    return f"getattr({obj_e[1]}, 'None')"
                return f"{obj_e[1]}.{fld}"
            if obj_e[0] == "var" and obj_e[1] == "barriers":
                return f"barriers.{fld}"
            if obj_e[0] == "var" and obj_e[1] in self.ns and isinstance(self.ns[obj_e[1]], ModuleNs):
                return f"{obj_e[1]}.{fld}"
            if obj_e[0] == "field" and obj_e[1][0] == "var" and obj_e[1][1] in self.ns and isinstance(self.ns[obj_e[1][1]], ModuleNs):
                if fld == "None":
                    return f"getattr({obj_e[1][1]}.{obj_e[2]}, 'None')"
                return f"{obj_e[1][1]}.{obj_e[2]}.{fld}"
            return f"__res({self._emit_expr(obj_e, env)})[{fld!r}]"
        if k == "cast":
            _, _op, inner, ty = expr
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
            py_op = {"+": "+", "+%": "+", "+|": "+", "-": "-", "-%": "-", "-|": "-", "*": "*", "*%": "*", "*|": "*", "&": "&", "|": "|", "^": "^", "<<": "<<", "<<%": "<<", ">>": ">>", ">>%": ">>"}[op]
            res = f"(({a}) {py_op} ({b_}))"
            ty = self._infer_ty(le, env)
            if op in ("+%", "-%", "*%", "+|", "-|", "*|", "<<", "<<%", ">>%") and ty in ("u8", "u16", "u32", "u64", "usize", "i32", "i64"):
                return self._wrap_ty(res, ty)
            return res
        if k == "call":
            _, callee, arg_exprs = expr
            if callee[0] == "field" and callee[2] == "len":
                return f"len(__res({self._emit_expr(callee[1], env)}))"
            if callee[0] == "field" and callee[1][0] == "var" and callee[1][1] == "barriers":
                fn_name = callee[2]
                args_code = ", ".join(self._emit_expr(a, env) for a in arg_exprs)
                return f"barriers.{fn_name}({args_code})"
            if callee[0] == "field" and callee[1][0] == "var" and callee[1][1] in self.ns and isinstance(self.ns[callee[1][1]], ModuleNs):
                mod_name = callee[1][1]
                fn_name = callee[2]
                args_code = ", ".join(self._emit_expr(a, env) for a in arg_exprs)
                return f"{mod_name}.{fn_name}({args_code})"
            if callee[0] == "field" and callee[1][0] == "field" and callee[1][1][0] == "var" and callee[1][1][1] in self.ns:
                mod_name = callee[1][1][1]
                enum_name = callee[1][2]
                tag = callee[2]
                args_code = ", ".join(self._emit_expr(a, env) for a in arg_exprs)
                return f"{mod_name}.{enum_name}.{tag}({args_code})"
            if callee[0] == "field" and callee[1][0] == "var" and callee[1][1] in self.enums:
                args_code = ", ".join(self._emit_expr(a, env) for a in arg_exprs)
                return f"{callee[1][1]}.{callee[2]}({args_code})"
            args_code = ", ".join(self._emit_expr(a, env) for a in arg_exprs)
            return f"{self._emit_expr(callee, env)}({args_code})"
        raise ValueError(f"Unsupported expr: {expr!r}")


def compile_stack(
    brace_shell_src=None,
    wl_shm_src=None,
    compositor_blit_src=None,
    compositor_src=None,
    gfx2d_src=None,
    icons_src=None,
    secure_hud_src=None,
    shell_nav_src=None,
):
    ring_proto = CompiledStvModule(RING_PROTO_STV.read_text(encoding="utf-8"))
    wayland_wire = CompiledStvModule(WAYLAND_WIRE_STV.read_text(encoding="utf-8"))
    compositor = CompiledStvModule(
        compositor_src if compositor_src is not None else COMPOSITOR_STV.read_text(encoding="utf-8"),
        {"ring_proto": ring_proto, "wayland_wire": wayland_wire},
    )
    gfx2d = CompiledStvModule(gfx2d_src if gfx2d_src is not None else GFX2D_STV.read_text(encoding="utf-8"))
    icons = CompiledStvModule(
        icons_src if icons_src is not None else ICONS_STV.read_text(encoding="utf-8"),
        {"gfx2d": gfx2d, "typography": CompiledStvModule("")},
    )
    ramfb = CompiledStvModule(RAMFB_STV.read_text(encoding="utf-8"))
    virtio_input = CompiledStvModule(VIRTIO_INPUT_STV.read_text(encoding="utf-8"))
    brace_shell = CompiledStvModule(
        brace_shell_src if brace_shell_src is not None else BRACE_SHELL_STV.read_text(encoding="utf-8")
    )
    wl_shm = CompiledStvModule(
        wl_shm_src if wl_shm_src is not None else WL_SHM_STV.read_text(encoding="utf-8"),
        {
            "brace_shell": brace_shell,
            "ring_proto": ring_proto,
            "wayland_wire": wayland_wire,
        },
    )
    compositor_blit = CompiledStvModule(
        compositor_blit_src if compositor_blit_src is not None else COMPOSITOR_BLIT_STV.read_text(encoding="utf-8"),
        {
            "brace_shell": brace_shell,
            "compositor": compositor,
            "ring_proto": ring_proto,
            "wayland_wire": wayland_wire,
            "gfx2d": gfx2d,
            "ramfb": ramfb,
            "virtio_input": virtio_input,
            "wl_shm": wl_shm,
        },
    )
    secure_hud = CompiledStvModule(
        secure_hud_src if secure_hud_src is not None else SECURE_HUD_STV.read_text(encoding="utf-8")
    )
    shell_nav = CompiledStvModule(
        shell_nav_src if shell_nav_src is not None else SHELL_NAV_STV.read_text(encoding="utf-8")
    )
    return {
        "ring_proto": ring_proto,
        "wayland_wire": wayland_wire,
        "compositor": compositor,
        "gfx2d": gfx2d,
        "icons": icons,
        "ramfb": ramfb,
        "virtio_input": virtio_input,
        "brace_shell": brace_shell,
        "wl_shm": wl_shm,
        "compositor_blit": compositor_blit,
        "secure_hud": secure_hud,
        "shell_nav": shell_nav,
    }


def put_u32_le(buf, off, v):
    buf[off] = v & 0xFF
    buf[off + 1] = (v >> 8) & 0xFF
    buf[off + 2] = (v >> 16) & 0xFF
    buf[off + 3] = (v >> 24) & 0xFF


def get_u32_le(buf, off):
    return buf[off] | (buf[off + 1] << 8) | (buf[off + 2] << 16) | (buf[off + 3] << 24)


def make_wl_msg(obj_id, opcode, words):
    size_bytes = 8 + 4 * len(words)
    buf = [0] * size_bytes
    put_u32_le(buf, 0, obj_id)
    put_u32_le(buf, 4, ((size_bytes & 0xFFFF) << 16) | (opcode & 0xFFFF))
    for i, w in enumerate(words):
        put_u32_le(buf, 8 + 4 * i, w & 0xFFFFFFFF)
    return buf


def make_wl_str_msg(obj_id, opcode, s_bytes, extra_words=()):
    str_len = len(s_bytes) + 1
    pad = (4 - (str_len & 3)) & 3
    total = 8 + 4 + str_len + pad + 4 * len(extra_words)
    buf = [0] * total
    put_u32_le(buf, 0, obj_id)
    put_u32_le(buf, 4, ((total & 0xFFFF) << 16) | (opcode & 0xFFFF))
    put_u32_le(buf, 8, str_len)
    for i, b in enumerate(s_bytes):
        buf[12 + i] = b
    off = 12 + str_len + pad
    for i, w in enumerate(extra_words):
        put_u32_le(buf, off + 4 * i, w & 0xFFFFFFFF)
    return buf


def make_wl_bind_msg(reg_id, global_name, iface_bytes, version, new_id):
    str_len = len(iface_bytes) + 1
    pad = (4 - (str_len & 3)) & 3
    total = 8 + 4 + 4 + str_len + pad + 4 + 4
    buf = [0] * total
    put_u32_le(buf, 0, reg_id)
    put_u32_le(buf, 4, ((total & 0xFFFF) << 16) | 0)
    put_u32_le(buf, 8, global_name)
    put_u32_le(buf, 12, str_len)
    for i, b in enumerate(iface_bytes):
        buf[16 + i] = b
    off = 16 + str_len + pad
    put_u32_le(buf, off, version)
    put_u32_le(buf, off + 4, new_id)
    return buf


def run_oracle_suite(mods):
    bs = mods["brace_shell"]
    ww = mods["wayland_wire"]
    wl = mods["wl_shm"]
    cb = mods["compositor_blit"]
    rf = mods["ramfb"]
    vi = mods["virtio_input"]

    ws = bs.call("shell_init", [64, 64, 256])
    srv = wl.call("wl_server_init", [])

    r = bs.call("register_domain", [ws, 0, 9000, 1])
    assert r.tag == "Ok", f"sys domain register failed: {r}"
    r = bs.call("register_domain", [ws, 1, 9001, 1])
    assert r.tag == "Ok", f"dom1 register failed: {r}"
    r = bs.call("register_domain", [ws, 2, 9002, 1])
    assert r.tag == "Ok", f"dom2 register failed: {r}"

    opt_none = getattr(ww.enums["Option"], "None")
    opt_some = ww.enums["Option"].Some

    ev_out = [0] * 512
    reg_msg = make_wl_msg(ww.consts["WL_DISPLAY_ID"], ww.consts["WL_DISPLAY_GET_REGISTRY"], [2])
    res = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, reg_msg, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out])
    assert res.tag == "Ok", f"get_registry failed: {res}"
    assert res.value["emitted_event_bytes"] >= 80, f"expected registry globals: {res.value}"

    for gname, ver, nid in (
        (wl.consts["GLOBAL_NAME_WL_COMPOSITOR"], 4, 10),
        (wl.consts["GLOBAL_NAME_WL_SHM"], 1, 11),
        (wl.consts["GLOBAL_NAME_XDG_WM_BASE"], 2, 12),
        (wl.consts["GLOBAL_NAME_WL_SEAT"], 5, 13),
    ):
        bm = make_wl_bind_msg(2, gname, b"wl_x", ver, nid)
        bres = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, bm, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out])
        assert bres.tag == "Ok", f"bind global {gname} failed: {bres}"

    t_bind = make_wl_msg(13, wl.consts["WL_SEAT_GET_TOUCH"], [14])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, t_bind, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
    k_bind = make_wl_msg(13, wl.consts["WL_SEAT_GET_KEYBOARD"], [15])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, k_bind, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"

    cs_msg = make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [20])
    z_bad = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cs_msg, opt_none, 10, 20, bs.consts["Z_SYSTEM_HUD"], ev_out])
    assert z_bad.tag == "Err" and z_bad.value.tag == "UnauthorizedZLevel", f"R1 wire Z>=1000 not rejected: {z_bad}"
    z_bad2 = bs.call("register_surface_checked", [ws, 999, 1, 0, 0, 8, 8, 32, bs.consts["Z_SYSTEM_HUD"], True, 777])
    assert z_bad2.tag == "Err" and z_bad2.value.tag == "UnauthorizedZLevel", f"R1 direct Z>=1000 not rejected: {z_bad2}"
    z_bad3 = bs.call("register_surface_checked", [ws, 998, 1, 0, 0, 8, 8, 32, bs.consts["Z_SPLIT_DIVIDER"], True, 778])
    assert z_bad3.tag == "Err" and z_bad3.value.tag == "UnauthorizedZLevel", f"R1 direct Z>=300 not rejected: {z_bad3}"

    z_sys = bs.call("register_surface_checked", [ws, 500, 0, 56, 56, 4, 4, 16, bs.consts["Z_SYSTEM_HUD"], True, 800])
    assert z_sys.tag == "Ok", f"system domain Z_SYSTEM_HUD rejected: {z_sys}"
    bs.call("teardown_domain_isolated", [ws, 0])
    bs.call("register_domain", [ws, 0, 9000, 1])

    cs_ok = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cs_msg, opt_none, 10, 20, bs.consts["Z_APP_SURFACE"], ev_out])
    assert cs_ok.tag == "Ok", f"create_surface failed: {cs_ok}"

    xdg_msg = make_wl_msg(12, wl.consts["XDG_WM_BASE_GET_XDG_SURFACE"], [21, 20])
    xdg_res = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, xdg_msg, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out])
    assert xdg_res.tag == "Ok" and xdg_res.value["emitted_event_bytes"] == ww.consts["XDG_SURFACE_CONFIGURE_BYTES"]
    xdg_ser1 = get_u32_le(ev_out, 8)
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(21, ww.consts["XDG_SURFACE_ACK_CONFIGURE"], [xdg_ser1]), opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"

    memfd_dom1 = StvStruct({
        "valid": True,
        "revoked": False,
        "domain_id": 1,
        "cap_id": 77,
        "backing_obj_id": 500,
        "pool_paddr": 0x10000000,
        "pool_bytes": 4096,
        "gen_epoch": 1,
    })
    memfd_revoked = StvStruct({
        "valid": True,
        "revoked": True,
        "domain_id": 1,
        "cap_id": 78,
        "backing_obj_id": 501,
        "pool_paddr": 0x10001000,
        "pool_bytes": 4096,
        "gen_epoch": 1,
    })

    xd_err = wl.call("wl_register_memfd_pool", [srv, 2, 31, memfd_dom1])
    assert xd_err.tag == "Err" and xd_err.value.tag == "CrossDomainMemfdDenied", f"cross-domain memfd accepted: {xd_err}"
    rv_err = wl.call("wl_register_memfd_pool", [srv, 1, 31, memfd_revoked])
    assert rv_err.tag == "Err" and rv_err.value.tag == "MemfdExpiredOrRevoked", f"revoked memfd accepted: {rv_err}"

    cp_msg = make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [30, 4096])
    cp_missing = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cp_msg, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out])
    assert cp_missing.tag == "Err" and cp_missing.value.tag == "MissingScmRightsFd"
    cp_ok = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cp_msg, opt_some(memfd_dom1), 0, 0, bs.consts["Z_APP_SURFACE"], ev_out])
    assert cp_ok.tag == "Ok", f"create_pool failed: {cp_ok}"

    cb_ovf1 = make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [99, 0, 65536, 65536, 262144, wl.consts["WL_SHM_FORMAT_XRGB8888"]])
    ovf_res1 = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cb_ovf1, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out])
    assert ovf_res1.tag == "Err" and ovf_res1.value.tag == "IntegerOverflow", f"R2 width*height*4 overflow not caught: {ovf_res1}"

    cb_ovf2 = make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [98, 0x7FFFFF00, 8, 8, 32, wl.consts["WL_SHM_FORMAT_XRGB8888"]])
    ovf_res2 = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cb_ovf2, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out])
    assert ovf_res2.tag == "Err", f"R2 huge offset OOB not caught: {ovf_res2}"

    cb_oob = make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [97, 3840, 16, 8, 64, wl.consts["WL_SHM_FORMAT_XRGB8888"]])
    oob_res = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cb_oob, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out])
    assert oob_res.tag == "Err" and oob_res.value.tag == "SliceOutOfBounds", f"R3 OOB slice not caught: {oob_res}"

    cb_ok_msg = make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [40, 0, 8, 8, 32, wl.consts["WL_SHM_FORMAT_XRGB8888"]])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cb_ok_msg, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"

    att_msg = make_wl_msg(20, ww.consts["WL_SURFACE_ATTACH"], [40, 0, 0])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, att_msg, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"

    com_msg = make_wl_msg(20, ww.consts["WL_SURFACE_COMMIT"], [])
    com_res = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, com_msg, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out])
    assert com_res.tag == "Ok" and com_res.value["committed"] and com_res.value["committed_shell_surface_id"] > 0
    s1_id = com_res.value["committed_shell_surface_id"]

    assert cb.call("is_surface_unoccluded", [ws, s1_id]) is True

    pool_arena = [0] * 2048
    for idx in range(64):
        pool_arena[idx] = 0x00112233
    fb_pixels = [0] * 4096
    fb_info = StvStruct({
        "phys_base": 0x44000000,
        "fb_bytes": 16384,
        "width": 64,
        "height": 64,
        "stride": 256,
        "fourcc": rf.consts["RAMFB_FOURCC_XRGB8888"],
    })
    comp_res = cb.call("composite_workspace_to_ramfb", [ws, srv, pool_arena, 0x10000000, fb_info, fb_pixels, 0x00000010, True])
    assert comp_res.tag == "Ok", f"composite failed: {comp_res}"
    rep = comp_res.value
    assert rep["surfaces_composited"] == 1 and rep["hud_drawn"] is True and rep["hud_z"] == bs.consts["Z_SYSTEM_HUD"]
    assert fb_pixels[25 * 64 + 12] == 0x00112233, f"expected blitted pixel, got {hex(fb_pixels[25 * 64 + 12])}"
    assert fb_pixels[20 * 64 + 10] != 0x00112233, "expected Z_SYSTEM_HUD overlay over overlapping S1 top edge"
    assert fb_pixels[0] == 0x00000010
    hud_mid_x = rep["hud_x"] + (rep["hud_w"] // 2)
    hud_mid_y = rep["hud_y"] + (rep["hud_h"] // 2)
    assert fb_pixels[hud_mid_y * 64 + hud_mid_x] != 0x00000010, "expected Z_SYSTEM_HUD privacy pill rendered"
    assert cb.call("is_surface_unoccluded_with_hud", [ws, s1_id, True]) is False, "HUD overlap must report occluded"
    assert cb.call("is_surface_unoccluded_with_hud", [ws, s1_id, False]) is True

    memfd_dom2 = StvStruct({
        "valid": True,
        "revoked": False,
        "domain_id": 2,
        "cap_id": 88,
        "backing_obj_id": 600,
        "pool_paddr": 0x10001000,
        "pool_bytes": 4096,
        "gen_epoch": 1,
    })
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(ww.consts["WL_DISPLAY_ID"], ww.consts["WL_DISPLAY_GET_REGISTRY"], [2]), opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_SEAT"], b"wl_x", 5, 13), opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(13, wl.consts["WL_SEAT_GET_TOUCH"], [91]), opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
    assert wl.call("wl_register_memfd_pool", [srv, 2, 32, memfd_dom2]).tag == "Ok"
    assert wl.call("wl_create_shm_buffer", [srv, 2, 32, 41, 0, 10, 10, 40, wl.consts["WL_SHM_FORMAT_ARGB8888"]]).tag == "Ok"
    for idx in range(1024, 1124):
        pool_arena[idx] = 0x80AA0000
    assert wl.call("wl_create_surface", [srv, ws, 2, 22, 14, 24, 200]).tag == "Ok"
    assert wl.call("wl_attach_surface_buffer", [srv, 2, 22, 41, 0, 0]).tag == "Ok"
    s2_res = wl.call("wl_commit_surface", [srv, ws, 2, 22])
    assert s2_res.tag == "Ok"
    s2_id = s2_res.value

    assert cb.call("is_surface_unoccluded", [ws, s1_id]) is False, "occluded S1 must report unoccluded=false"
    assert cb.call("is_surface_unoccluded", [ws, s2_id]) is True, "top S2 must report unoccluded=true"

    comp_res2 = cb.call("composite_workspace_to_ramfb", [ws, srv, pool_arena, 0x10000000, fb_info, fb_pixels, 0x00000010, False])
    assert comp_res2.tag == "Ok" and comp_res2.value["surfaces_composited"] == 2
    assert fb_pixels[21 * 64 + 11] == 0x00112233
    assert fb_pixels[25 * 64 + 15] != 0x00112233 and fb_pixels[25 * 64 + 15] != 0x00000010

    wire_out = [0] * 64
    tev1 = StvStruct({"kind": vi.consts["TOUCH_DOWN"], "slot": 0, "x_px": 11, "y_px": 21, "timestamp_ns": 10000000})
    rt1 = cb.call("route_virtio_touch_to_wayland", [ws, srv, tev1, 90, 1, 1, wire_out])
    assert rt1.tag == "Ok"
    assert rt1.value["target_surface_id"] == s1_id and rt1.value["target_domain_id"] == 1
    assert rt1.value["wl_touch_obj"] == 14 and rt1.value["local_x_24_8"] == 256 and rt1.value["local_y_24_8"] == 256
    assert get_u32_le(wire_out, 0) == 14 and get_u32_le(wire_out, 16) == 20

    tev2 = StvStruct({"kind": vi.consts["TOUCH_DOWN"], "slot": 0, "x_px": 15, "y_px": 25, "timestamp_ns": 20000000})
    rt2 = cb.call("route_virtio_touch_to_wayland", [ws, srv, tev2, 91, 2, 2, wire_out])
    assert rt2.tag == "Ok"
    assert rt2.value["target_surface_id"] == s2_id and rt2.value["target_domain_id"] == 2
    assert rt2.value["local_x_24_8"] == 256 and rt2.value["local_y_24_8"] == 256

    kev = StvStruct({"ev_type": vi.consts["EV_KEY"], "code": 28, "value": 1})
    rk = cb.call("route_virtio_key_to_wayland", [ws, srv, kev, 11, 21, 92, 3, 30, wire_out])
    assert rk.tag == "Ok"
    assert rk.value["target_surface_id"] == s1_id and rk.value["wl_keyboard_obj"] == 15
    assert rk.value["wire_bytes"] == 24 and get_u32_le(wire_out, 16) == 28

    for oob_x, oob_y in ((0xFFFFFFFF, 10), (10, 0xFFFFFFFF), (64, 10), (10, 64)):
        tev_oob = StvStruct({"kind": vi.consts["TOUCH_DOWN"], "slot": 0, "x_px": oob_x, "y_px": oob_y, "timestamp_ns": 25000000})
        rt_oob = cb.call("route_virtio_touch_to_wayland", [ws, srv, tev_oob, 91, 2, 4, wire_out])
        assert rt_oob.tag == "Err" and rt_oob.value.tag == "SurfaceNotFound", f"OOB/negative touch {(oob_x, oob_y)} accepted: {rt_oob}"

    memfd_dom3 = StvStruct({
        "valid": True,
        "revoked": False,
        "domain_id": 3,
        "cap_id": 89,
        "backing_obj_id": 601,
        "pool_paddr": 0x10002000,
        "pool_bytes": 4096,
        "gen_epoch": 1,
    })
    assert bs.call("register_domain", [ws, 3, 9003, 1]).tag == "Ok"
    assert wl.call("wl_register_memfd_pool", [srv, 3, 33, memfd_dom3]).tag == "Ok"
    assert wl.call("wl_create_shm_buffer", [srv, 3, 33, 42, 0, 8, 8, 32, wl.consts["WL_SHM_FORMAT_ARGB8888"]]).tag == "Ok"
    assert wl.call("wl_create_surface", [srv, ws, 3, 23, 10, 20, 250]).tag == "Ok"
    assert wl.call("wl_attach_surface_buffer", [srv, 3, 23, 42, 0, 0]).tag == "Ok"
    assert wl.call("wl_commit_surface", [srv, ws, 3, 23]).tag == "Ok"
    assert cb.call("is_surface_unoccluded", [ws, s1_id]) is False, "zero-alpha invisible surface must still occlude s1"
    bs.call("teardown_domain_isolated", [ws, 3])

    rev_cnt = wl.call("wl_revoke_memfd_pool", [srv, 1, 77])
    assert rev_cnt == 1
    att_after = wl.call("wl_attach_surface_buffer", [srv, 1, 20, 40, 0, 0])
    assert att_after.tag == "Err", f"revoked pool buffer still attachable: {att_after}"

    base_pools = wl.call("wl_active_pool_count", [srv])
    base_bufs = wl.call("wl_active_buffer_count", [srv])
    base_surfs = wl.call("wl_active_surface_count", [srv])
    base_objs = wl.call("wl_active_obj_count", [srv])
    base_shell_surfs = bs.call("active_surface_count", [ws])

    memfd_life = StvStruct({
        "valid": True,
        "revoked": False,
        "domain_id": 2,
        "cap_id": 99,
        "backing_obj_id": 699,
        "pool_paddr": 0x10000000,
        "pool_bytes": 4096,
        "gen_epoch": 1,
    })

    for cycle in range(40):
        pid = 1000 + cycle * 10
        bid = 1001 + cycle * 10
        sid = 1002 + cycle * 10
        xid = 1003 + cycle * 10
        tid = 1004 + cycle * 10

        cp_c = make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [pid, 4096])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cp_c, opt_some(StvStruct({**memfd_life, "domain_id": 1, "cap_id": 900 + cycle, "backing_obj_id": 1900 + cycle})), 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
        cb_c = make_wl_msg(pid, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [bid, 0, 8, 8, 32, wl.consts["WL_SHM_FORMAT_XRGB8888"]])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cb_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
        cs_c = make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [sid])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cs_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
        gx_c = make_wl_msg(12, wl.consts["XDG_WM_BASE_GET_XDG_SURFACE"], [xid, sid])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, gx_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
        gt_c = make_wl_msg(xid, wl.consts["XDG_SURFACE_GET_TOPLEVEL"], [tid])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, gt_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
        cfg_ser_c = get_u32_le(ev_out, ww.consts["XDG_TOPLEVEL_CONFIGURE_BYTES"] + 8)
        ack_c = make_wl_msg(xid, ww.consts["XDG_SURFACE_ACK_CONFIGURE"], [cfg_ser_c])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, ack_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
        at_c = make_wl_msg(sid, ww.consts["WL_SURFACE_ATTACH"], [bid, 0, 0])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, at_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
        cm_c = make_wl_msg(sid, ww.consts["WL_SURFACE_COMMIT"], [])
        cm_res_c = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cm_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out])
        assert cm_res_c.tag == "Ok" and cm_res_c.value["committed"]

        pd_c = make_wl_msg(pid, wl.consts["WL_SHM_POOL_DESTROY"], [])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, pd_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
        assert wl.call("wl_find_committed_buffer_for_shell_surface", [srv, cm_res_c.value["committed_shell_surface_id"]]).tag == "Some", "buffer must outlive wl_shm_pool.destroy"

        cb_after_pd = make_wl_msg(pid, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [bid + 1, 0, 8, 8, 32, wl.consts["WL_SHM_FORMAT_XRGB8888"]])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cb_after_pd, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Err"

        td_c = make_wl_msg(tid, wl.consts["XDG_TOPLEVEL_DESTROY"], [])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, td_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
        xd_c = make_wl_msg(xid, wl.consts["XDG_SURFACE_DESTROY"], [])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, xd_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
        sd_c = make_wl_msg(sid, wl.consts["WL_SURFACE_DESTROY"], [])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, sd_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
        bd_c = make_wl_msg(bid, wl.consts["WL_BUFFER_DESTROY"], [])
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, bd_c, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"

    assert wl.call("wl_active_pool_count", [srv]) == base_pools, "pool slot leaked across lifecycle cycles"
    assert wl.call("wl_active_buffer_count", [srv]) == base_bufs, "buffer slot leaked across lifecycle cycles"
    assert wl.call("wl_active_surface_count", [srv]) == base_surfs, "wl_surface slot leaked across lifecycle cycles"
    assert wl.call("wl_active_obj_count", [srv]) == base_objs, "wl_obj slot leaked across lifecycle cycles"
    assert bs.call("active_surface_count", [ws]) == base_shell_surfs, "ShellSurface slot leaked on wl_surface.destroy"

    cp_empty = make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [310, 4096])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cp_empty, opt_some(StvStruct({**memfd_life, "domain_id": 1, "cap_id": 980, "backing_obj_id": 1980})), 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
    pd_empty = make_wl_msg(310, wl.consts["WL_SHM_POOL_DESTROY"], [])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, pd_empty, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
    assert wl.call("wl_active_pool_count", [srv]) == base_pools, "empty pool destroy leaked pool slot"

    cp_rs = make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [311, 4096])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cp_rs, opt_some(StvStruct({**memfd_life, "domain_id": 1, "cap_id": 981, "backing_obj_id": 1981})), 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
    cb_rs = make_wl_msg(311, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [312, 0, 8, 8, 32, wl.consts["WL_SHM_FORMAT_XRGB8888"]])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cb_rs, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"

    rs_grow_oob = make_wl_msg(311, wl.consts["WL_SHM_POOL_RESIZE"], [8192])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, rs_grow_oob, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Err"
    rs_shrink_bad = make_wl_msg(311, wl.consts["WL_SHM_POOL_RESIZE"], [128])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, rs_shrink_bad, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Err", "must reject shrink below active buffer"
    rs_shrink_ok = make_wl_msg(311, wl.consts["WL_SHM_POOL_RESIZE"], [1024])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, rs_shrink_ok, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
    pb_val = wl.call("wl_pool_bytes", [srv, 1, 311])
    assert pb_val.tag == "Some" and pb_val.value == 1024, f"pool_bytes not shrunk: {pb_val}"
    cb_after_shrink = make_wl_msg(311, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [313, 1024, 8, 8, 32, wl.consts["WL_SHM_FORMAT_XRGB8888"]])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, cb_after_shrink, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Err"

    bd_rs = make_wl_msg(312, wl.consts["WL_BUFFER_DESTROY"], [])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, bd_rs, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, rs_shrink_bad, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
    pd_rs = make_wl_msg(311, wl.consts["WL_SHM_POOL_DESTROY"], [])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, pd_rs, opt_none, 0, 0, bs.consts["Z_APP_SURFACE"], ev_out]).tag == "Ok"
    assert wl.call("wl_active_pool_count", [srv]) == base_pools

    run_compositor_isolation_regressions(mods, ev_out, opt_none, opt_some)


def run_compositor_isolation_regressions(mods, ev_out, opt_none, opt_some):
    bs = mods["brace_shell"]
    ww = mods["wayland_wire"]
    wl = mods["wl_shm"]
    cb = mods["compositor_blit"]
    comp_mod = mods["compositor"]
    rp = mods["ring_proto"]
    g2 = mods["gfx2d"]
    ic = mods["icons"]
    sh = mods["secure_hud"]
    sn = mods["shell_nav"]
    vi = mods["virtio_input"]

    ws2 = bs.call("shell_init", [64, 64, 256])
    srv2 = wl.call("wl_server_init", [])
    assert bs.call("register_domain", [ws2, 0, 9000, 1]).tag == "Ok"
    assert bs.call("register_domain", [ws2, 1, 9001, 1]).tag == "Ok"
    assert bs.call("register_domain", [ws2, 2, 9002, 1]).tag == "Ok"

    assert bs.call("register_app_surface", [ws2, 0, 1, 0, 0, 8, 8, 32, 100, True, 123]).tag == "Err", "surface_id=0 must fail"
    assert bs.call("register_app_surface", [ws2, 5, 1, 0, 0, 8, 8, 33, 100, True, 123]).tag == "Err", "unaligned stride must fail"

    assert bs.call("register_surface_checked", [ws2, 10, 1, 0, 0, 64, 64, 256, bs.consts["Z_APP_SURFACE"], True, 500]).tag == "Ok"
    assert bs.call("register_surface_checked", [ws2, 20, 0, 8, 8, 48, 48, 192, bs.consts["Z_SYSTEM_PERMISSION"], True, 600]).tag == "Ok"
    tick_inp = StvStruct({
        "sensors": StvStruct({"camera": False, "mic": False, "location": False, "raw_net_sandbox": False}),
        "hw_overlay_active": False,
        "touch_down": False,
        "spring_settled": True,
        "video_playing": False,
        "deep_idle": True,
        "touch_events": 0,
        "admitted_notifs": 0,
        "spring_pos_q16": 0,
        "spring_vel_q16": 0,
        "spring_target_q16": 0,
    })
    tout = bs.call("run_shell_frame_tick", [ws2, tick_inp])
    assert tout["scanout_mode"].tag == "BlitComposite", f"DirectZeroCopy must be blocked with active Z>=300 overlay: {tout['scanout_mode']}"
    assert bs.call("shell_direct_scanout_obj", [ws2]) == 0
    assert tout["refresh_hz"].tag != "Hz1", "dirty surfaces must not drop to Hz1"

    ws_sys_only = bs.call("shell_init", [64, 64, 256])
    assert bs.call("register_domain", [ws_sys_only, 0, 9000, 1]).tag == "Ok"
    assert bs.call("register_surface_checked", [ws_sys_only, 21, 0, 0, 0, 32, 32, 128, bs.consts["Z_IME_KEYBOARD"], True, 601]).tag == "Ok"
    tout_sys = bs.call("run_shell_frame_tick", [ws_sys_only, tick_inp])
    assert tout_sys["scanout_mode"].tag == "BlitComposite", "dirty system-only surface must not return IdleNoDamage"

    assert bs.call("push_nav_dest", [ws2, 1, 42]).tag == "Ok"
    assert bs.call("predictive_back_commit_domain", [ws2, 1, 1500, 0]).value is False, "out-of-range progress_permille must not commit"
    assert bs.call("predictive_back_commit_domain_checked", [ws2, 1, 99999, 500, 0]).tag == "Err", "wrong frame_cap_id must fail"
    assert bs.call("predictive_back_commit_domain_checked", [ws2, 1, 9001, 500, 0]).value is True

    m1 = StvStruct({"valid": True, "revoked": False, "domain_id": 1, "cap_id": 101, "backing_obj_id": 5001, "pool_paddr": 0x10000000, "pool_bytes": 4096, "gen_epoch": 1})
    m2 = StvStruct({"valid": True, "revoked": False, "domain_id": 2, "cap_id": 201, "backing_obj_id": 5002, "pool_paddr": 0x10001000, "pool_bytes": 4096, "gen_epoch": 1})
    assert wl.call("wl_register_memfd_pool", [srv2, 1, 10, m1]).tag == "Ok"
    assert wl.call("wl_register_memfd_pool", [srv2, 2, 10, m2]).tag == "Ok"
    assert wl.call("wl_create_shm_buffer", [srv2, 1, 10, 20, 0, 8, 8, 32, wl.consts["WL_SHM_FORMAT_XRGB8888"]]).tag == "Ok"
    assert wl.call("wl_create_shm_buffer", [srv2, 2, 10, 20, 0, 8, 8, 32, wl.consts["WL_SHM_FORMAT_XRGB8888"]]).tag == "Ok", "cross-domain pool_id/buffer_id collision"
    assert wl.call("wl_create_surface", [srv2, ws2, 2, 30, 0, 0, 100]).tag == "Ok"
    assert wl.call("wl_attach_surface_buffer", [srv2, 2, 30, 20, 0, 0]).tag == "Ok", "cross-domain buffer_id collision on attach"

    assert wl.call("wl_revoke_memfd_pool", [srv2, 1, 101]) == 1
    assert wl.call("wl_create_shm_buffer", [srv2, 1, 10, 21, 0, 8, 8, 32, wl.consts["WL_SHM_FORMAT_XRGB8888"]]).tag == "Err"
    m1_new = StvStruct({"valid": True, "revoked": False, "domain_id": 1, "cap_id": 102, "backing_obj_id": 5003, "pool_paddr": 0x10002000, "pool_bytes": 4096, "gen_epoch": 2})
    assert wl.call("wl_register_memfd_pool", [srv2, 1, 10, m1_new]).tag == "Ok"
    assert wl.call("wl_create_shm_buffer", [srv2, 1, 10, 22, 0, 8, 8, 32, wl.consts["WL_SHM_FORMAT_XRGB8888"]]).tag == "Ok", "stale revoked pool must not shadow re-registered pool"

    assert wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_msg(ww.consts["WL_DISPLAY_ID"], ww.consts["WL_DISPLAY_GET_REGISTRY"], [2]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_COMPOSITOR"], b"wl_x", 4, 10), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_SHM"], b"wl_x", 1, 11), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_SEAT"], b"wl_x", 5, 13), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_msg(13, wl.consts["WL_SEAT_GET_TOUCH"], [14]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [30, 4096]), opt_some(m1_new), 0, 0, 100, ev_out]).tag == "Ok"

    buf_before = wl.call("wl_active_buffer_count", [srv2])
    coll_res = wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [10, 0, 8, 8, 32, 1]), opt_none, 0, 0, 100, ev_out])
    assert coll_res.tag == "Err" and coll_res.value.tag == "ObjectAlreadyExists"
    assert wl.call("wl_active_buffer_count", [srv2]) == buf_before, "ObjectAlreadyExists leaked buffer slot"

    surf_before = wl.call("wl_active_surface_count", [srv2])
    coll_surf = wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [11]), opt_none, 0, 0, 100, ev_out])
    assert coll_surf.tag == "Err" and coll_surf.value.tag == "ObjectAlreadyExists"
    assert wl.call("wl_active_surface_count", [srv2]) == surf_before, "ObjectAlreadyExists leaked surface slot"

    pool_before = wl.call("wl_active_pool_count", [srv2])
    coll_pool = wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [10, 4096]), opt_some(m1_new), 0, 0, 100, ev_out])
    assert coll_pool.tag == "Err" and coll_pool.value.tag == "ObjectAlreadyExists"
    assert wl.call("wl_active_pool_count", [srv2]) == pool_before, "ObjectAlreadyExists leaked pool slot"

    for sync_i in range(150):
        sync_msg = make_wl_msg(ww.consts["WL_DISPLAY_ID"], ww.consts["WL_DISPLAY_SYNC"], [5000 + sync_i])
        assert wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, sync_msg, opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [40]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [41, 0, 64, 64, 256, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Err"
    assert wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [41, 0, 8, 8, 32, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_msg(40, ww.consts["WL_SURFACE_ATTACH"], [41, 0, 0]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    cm40 = wl.call("wl_dispatch_wire_msg", [srv2, ws2, 1, make_wl_msg(40, ww.consts["WL_SURFACE_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert cm40.tag == "Ok"
    sh40_id = cm40.value["committed_shell_surface_id"]
    assert wl.call("wl_revoke_memfd_pool_in_workspace", [srv2, ws2, 1, 102]) == 2
    assert bs.call("shell_find_surface", [ws2, sh40_id]).tag == "None", "revoked pool must clear ShellSurface in workspace"

    assert wl.call("wl_teardown_domain", [srv2, ws2, 1]) >= 1
    assert wl.call("wl_teardown_domain", [srv2, ws2, 2]) >= 1

    ws_hud = bs.call("shell_init", [64, 64, 256])
    srv_hud = wl.call("wl_server_init", [])
    assert bs.call("register_domain", [ws_hud, 0, 9000, 1]).tag == "Ok"
    assert bs.call("register_domain", [ws_hud, 1, 9001, 1]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud, ws_hud, 1, make_wl_msg(ww.consts["WL_DISPLAY_ID"], ww.consts["WL_DISPLAY_GET_REGISTRY"], [2]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud, ws_hud, 1, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_COMPOSITOR"], b"wl_x", 4, 10), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud, ws_hud, 1, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_SHM"], b"wl_x", 1, 11), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud, ws_hud, 1, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_SEAT"], b"wl_x", 5, 13), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud, ws_hud, 1, make_wl_msg(13, wl.consts["WL_SEAT_GET_TOUCH"], [14]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud, ws_hud, 1, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [20]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    m_hud = StvStruct({"valid": True, "revoked": False, "domain_id": 1, "cap_id": 700, "backing_obj_id": 7001, "pool_paddr": 0x10000000, "pool_bytes": 32768, "gen_epoch": 1})
    assert wl.call("wl_dispatch_wire_msg", [srv_hud, ws_hud, 1, make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [30, 32768]), opt_some(m_hud), 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud, ws_hud, 1, make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [40, 0, 64, 64, 256, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud, ws_hud, 1, make_wl_msg(20, ww.consts["WL_SURFACE_ATTACH"], [40, 0, 0]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    cm_hud = wl.call("wl_dispatch_wire_msg", [srv_hud, ws_hud, 1, make_wl_msg(20, ww.consts["WL_SURFACE_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert cm_hud.tag == "Ok"
    sh_hud_app = cm_hud.value["committed_shell_surface_id"]
    assert bs.call("register_surface_checked", [ws_hud, 77, 0, 8, 8, 48, 16, 192, bs.consts["Z_SYSTEM_HUD"], True, 888]).tag == "Ok"
    assert cb.call("is_surface_unoccluded_with_hud", [ws_hud, 77, True]) is False, "Z=1000 surface overlapped by HUD must be occluded"
    assert cb.call("is_surface_unoccluded_with_hud", [ws_hud, sh_hud_app, True]) is False

    wire_drop = [0] * 64
    tev_sys = StvStruct({"kind": vi.consts["TOUCH_DOWN"], "slot": 0, "x_px": 12, "y_px": 12, "timestamp_ns": 1000})
    assert cb.call("route_virtio_touch_to_wayland", [ws_hud, srv_hud, tev_sys, 555, 0, 1, wire_drop]).tag == "Err", "unbound system surface must not use fallback_touch_obj"
    bs.call("destroy_surface", [ws_hud, 0, 77])
    bs.call("shell_set_privacy", [ws_hud, True])
    assert cb.call("route_virtio_touch_to_wayland", [ws_hud, srv_hud, tev_sys, 0, 1, 1, wire_drop]).tag == "Err", "touch inside Z=1000 privacy HUD must be blocked"
    tev_below_hud = StvStruct({"kind": vi.consts["TOUCH_DOWN"], "slot": 0, "x_px": 12, "y_px": 40, "timestamp_ns": 2000})
    assert cb.call("route_virtio_touch_to_wayland", [ws_hud, srv_hud, tev_below_hud, 0, 1, 2, wire_drop]).tag == "Ok"

    c = comp_mod.call("compositor_init", [64, 64, 256])
    assert comp_mod.call("register_surface", [c, 1, 99, True, 0, 0, 64, 64, 1000, True]).tag == "Err", "compositor must reject non-system z>=300"
    assert comp_mod.call("register_surface", [c, 1, 1, True, 0, 0, 64, 64, 100, True]).tag == "Ok"
    assert comp_mod.call("register_surface", [c, 2, 2, True, 0, 0, 64, 64, 100, True]).tag == "Ok"
    c1 = StvStruct({"surface_id": 1, "backing_obj_id": 701, "dma_slot": 0, "width": 64, "height": 64, "stride_bytes": 256, "format": rp.consts["DRM_FORMAT_ARGB8888"], "damage": StvStruct({"x": 0, "y": 0, "w": 64, "h": 64}), "acquire_fence_seq": 1, "opaque": True})
    assert comp_mod.call("apply_native_commit", [c, 1, c1]).tag == "Ok"
    c_alias = StvStruct({**c1, "surface_id": 2})
    assert comp_mod.call("apply_native_commit", [c, 2, c_alias]).tag == "Err", "compositor must reject cross-domain aliasing"
    c2 = StvStruct({**c1, "surface_id": 2, "backing_obj_id": 702})
    assert comp_mod.call("apply_native_commit", [c, 2, c2]).tag == "Ok"
    assert comp_mod.call("route_touch_hit_test", [c, StvStruct({"kind": 1, "slot": 0, "x_px": 10, "y_px": 10, "timestamp_ns": 1})]).tag == "None", "equal-Z cross-domain tie must reject"

    c_argb = comp_mod.call("compositor_init", [64, 64, 256])
    assert comp_mod.call("register_surface", [c_argb, 1, 1, False, 0, 0, 64, 64, 100, True]).tag == "Ok"
    assert comp_mod.call("apply_native_commit", [c_argb, 1, c1]).tag == "Ok"
    assert comp_mod.call("select_present_mode", [c_argb]).tag == "BlitComposite", "ARGB8888 && opaque must not DirectZeroCopy"

    c_dirty = comp_mod.call("compositor_init", [64, 64, 256])
    assert comp_mod.call("register_surface", [c_dirty, 1, 1, False, 0, 0, 32, 32, 100, True]).tag == "Ok"
    assert comp_mod.call("register_surface", [c_dirty, 2, 2, False, 0, 0, 64, 64, 200, True]).tag == "Ok"
    cx = StvStruct({**c1, "surface_id": 2, "backing_obj_id": 802, "format": rp.consts["DRM_FORMAT_XRGB8888"]})
    assert comp_mod.call("apply_native_commit", [c_dirty, 2, cx]).tag == "Ok"
    assert comp_mod.call("select_present_mode", [c_dirty]).tag == "DirectZeroCopy"
    c_low = StvStruct({**c1, "surface_id": 1, "backing_obj_id": 801, "width": 32, "height": 32, "stride_bytes": 128, "format": rp.consts["DRM_FORMAT_XRGB8888"], "damage": StvStruct({"x": 0, "y": 0, "w": 32, "h": 32})})
    assert comp_mod.call("apply_native_commit", [c_dirty, 1, c_low]).tag == "Ok"
    assert comp_mod.call("select_present_mode", [c_dirty]).tag == "BlitComposite", "dirty lower surface must not return IdleNoDamage"

    big_surf = g2.call("surface_full", [1080, 2400, 1080, 0x30000000])
    assert g2.call("scale_dp", [big_surf, 694]) > 0, "scale_dp must not wrap negative"
    ictx = ic.call("make_ctx", [StvStruct({"x": 0, "y": 0, "w": 30000000, "h": 30000000})])
    assert ic.call("ix", [ictx, 88]) > 0, "icons.ix must not wrap negative"

    assert sh.call("validate_hud_z_registration", [sh.enums["CallerRole"].NativeApp, 600]).tag == "Err"
    assert sh.call("validate_hud_z_registration", [sh.enums["CallerRole"].WaylandClient, 300]).tag == "Err"
    assert sh.call("validate_hud_z_registration", [sh.enums["CallerRole"].SystemCompositor, 600]).tag == "Ok"
    air_res = sh.call("toggle_quick_tile_interlocked", [sh.enums["QuickTileKind"].Airplane, StvStruct({"enabled": True, "hw_powered": False, "dma_detached": True}), True])
    assert air_res["hw_powered"] is False and air_res["dma_detached"] is True, "Airplane toggle must not bypass kill switch"
    pst = sh.call("prompt_lifecycle_show", [1, 0xCAFE])
    pst = sh.call("prompt_lifecycle_tick", [pst, 260])
    pst = sh.call("prompt_lifecycle_on_overlay_appear", [pst])
    pst = sh.call("prompt_lifecycle_on_overlay_clear", [pst])
    ptap = StvStruct({"occluding_overlay_count": 0, "unoccluded_dwell_ms": 260, "is_synthetic": False, "tap_in_accept_btn": True})
    assert sh.call("validate_permission_tap_bound", [pst, 1, 0xCAFE, ptap, 250]) is False, "dwell must reset after overlay clear"
    pst = sh.call("prompt_lifecycle_tick", [pst, 260])
    assert sh.call("validate_permission_tap_bound", [pst, 1, 0xCAFE, ptap, 250]) is True
    assert sh.call("admit_or_coalesce_notif", [sh.enums["NotifPriority"].CriticalSystem, StvStruct({"tokens": 0, "max_tokens": 4})])["decision"].tag == "Coalesced"
    nring = sh.call("notif_ring_init", [2, 2])
    assert sh.call("admit_notif_isolated", [sh.enums["CallerRole"].NativeApp, 10, sh.enums["NotifPriority"].Low, nring]).tag == "Admitted"
    assert sh.call("admit_notif_isolated", [sh.enums["CallerRole"].NativeApp, 10, sh.enums["NotifPriority"].Low, nring]).tag == "Admitted"
    assert sh.call("admit_notif_isolated", [sh.enums["CallerRole"].NativeApp, 10, sh.enums["NotifPriority"].Normal, nring]).tag == "Admitted", "Low flood must not starve Normal"

    nav0 = sn.call("nav_stack_init", [1])
    nav1 = sn.call("nav_push", [nav0, 2]).value
    bsess = sn.call("begin_edge_back", [nav1])
    bsess = sn.call("update_edge_back", [bsess, 500])
    nav2 = sn.call("nav_push", [nav1, 3]).value
    nav_after = sn.call("commit_edge_back_against_live", [bsess, nav2, 0])
    assert sn.call("nav_top", [nav_after]) == 3, "TOCTOU mid-gesture push must abort edge-back commit"

    ws_tie = bs.call("shell_init", [64, 64, 256])
    srv_tie = wl.call("wl_server_init", [])
    assert bs.call("register_domain", [ws_tie, 0, 9000, 1]).tag == "Ok"
    assert bs.call("register_domain", [ws_tie, 1, 9001, 1]).tag == "Ok"
    assert bs.call("register_domain", [ws_tie, 2, 9002, 1]).tag == "Ok"
    m_t1 = StvStruct({"valid": True, "revoked": False, "domain_id": 1, "cap_id": 801, "backing_obj_id": 8001, "pool_paddr": 0x10000000, "pool_bytes": 4096, "gen_epoch": 1})
    assert wl.call("wl_register_memfd_pool", [srv_tie, 1, 10, m_t1]).tag == "Ok"
    stride_bad = wl.call("wl_create_shm_buffer", [srv_tie, 1, 10, 20, 0, 8, 8, 34, wl.consts["WL_SHM_FORMAT_XRGB8888"]])
    assert stride_bad.tag == "Err" and stride_bad.value.tag == "InvalidGeometry", "unaligned stride must be rejected"
    stride_small = wl.call("wl_create_shm_buffer", [srv_tie, 1, 10, 20, 0, 8, 8, 28, wl.consts["WL_SHM_FORMAT_XRGB8888"]])
    assert stride_small.tag == "Err" and stride_small.value.tag == "InvalidGeometry", "stride < width*4 must be rejected"
    assert bs.call("register_surface_checked", [ws_tie, 101, 1, 0, 0, 32, 32, 128, 100, True, 8101]).tag == "Ok"
    assert bs.call("register_surface_checked", [ws_tie, 102, 2, 0, 0, 32, 32, 128, 100, True, 8102]).tag == "Ok"
    assert cb.call("hit_test_top_surface", [ws_tie, 16, 16]).tag == "None", "cross-domain equal-Z tie must return None"
    assert bs.call("register_surface_checked", [ws_tie, 103, 1, 0, 0, 32, 32, 128, 200, True, 8103]).tag == "Ok"
    ht_top = cb.call("hit_test_top_surface", [ws_tie, 16, 16])
    assert ht_top.tag == "Some" and ht_top.value["surface_id"] == 103, "higher Z must override lower cross-domain tie"

    run_wayland_protocol_tests(mods, ev_out, opt_none, opt_some)


def run_wayland_protocol_tests(mods, ev_out, opt_none, opt_some):
    bs = mods["brace_shell"]
    ww = mods["wayland_wire"]
    wl = mods["wl_shm"]
    cb = mods["compositor_blit"]
    vi = mods["virtio_input"]

    ws = bs.call("shell_init", [128, 128, 512])
    srv = wl.call("wl_server_init", [])
    wl.call("wl_server_init_in_place", [srv])
    bs.call("shell_init_in_place", [ws, 128, 128])
    assert bs.call("shell_screen_stride", [ws]) == 512
    assert bs.call("register_domain", [ws, 0, 9000, 1]).tag == "Ok"
    assert bs.call("register_domain", [ws, 1, 9001, 1]).tag == "Ok"
    assert bs.call("register_domain", [ws, 2, 9002, 1]).tag == "Ok"

    wl.call("wl_set_output_dims", [srv, 720, 1600, 2, 120000])

    reg_res = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(ww.consts["WL_DISPLAY_ID"], ww.consts["WL_DISPLAY_GET_REGISTRY"], [2]), opt_none, 0, 0, 100, ev_out])
    assert reg_res.tag == "Ok" and reg_res.value["emitted_event_bytes"] == 288, f"expected 8 globals (288 bytes), got {reg_res.value}"
    reg_bytes = bytes(ev_out[:reg_res.value["emitted_event_bytes"]])
    for expected_global in (
        b"wl_compositor\x00",
        b"wl_shm\x00",
        b"xdg_wm_base\x00",
        b"wl_seat\x00",
        b"wl_output\x00",
        b"wl_subcompositor\x00",
        b"wl_data_device_manager\x00",
        b"zwp_text_input_manager_v3\x00",
    ):
        assert expected_global in reg_bytes, f"missing global {expected_global!r}"

    for gname, ver, nid in (
        (wl.consts["GLOBAL_NAME_WL_COMPOSITOR"], 4, 10),
        (wl.consts["GLOBAL_NAME_WL_SHM"], 1, 11),
        (wl.consts["GLOBAL_NAME_XDG_WM_BASE"], 2, 12),
        (wl.consts["GLOBAL_NAME_WL_SEAT"], 5, 13),
        (wl.consts["GLOBAL_NAME_WL_SUBCOMPOSITOR"], 1, 15),
        (wl.consts["GLOBAL_NAME_WL_DATA_DEVICE_MANAGER"], 3, 16),
    ):
        r = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_bind_msg(2, gname, b"wl_g", ver, nid), opt_none, 0, 0, 100, ev_out])
        assert r.tag == "Ok"
        if gname == wl.consts["GLOBAL_NAME_WL_SEAT"]:
            assert r.value["emitted_event_bytes"] == ww.consts["WL_SEAT_CAPABILITIES_BYTES"]
            assert get_u32_le(ev_out, 8) == (ww.consts["WL_SEAT_CAP_POINTER"] | ww.consts["WL_SEAT_CAP_KEYBOARD"] | ww.consts["WL_SEAT_CAP_TOUCH"])

    out_bind = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_OUTPUT"], b"wl_output", 3, 14), opt_none, 0, 0, 100, ev_out])
    assert out_bind.tag == "Ok" and out_bind.value["emitted_event_bytes"] > 64
    assert get_u32_le(ev_out, 0) == 14 and (get_u32_le(ev_out, 4) & 0xFFFF) == ww.consts["WL_OUTPUT_EVENT_GEOMETRY"]

    kbd_bind = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(13, wl.consts["WL_SEAT_GET_KEYBOARD"], [17]), opt_none, 0, 0, 100, ev_out])
    assert kbd_bind.tag == "Ok"
    assert kbd_bind.value["emitted_event_bytes"] == ww.consts["WL_KEYBOARD_KEYMAP_BYTES"] + ww.consts["WL_KEYBOARD_REPEAT_INFO_BYTES"]
    assert get_u32_le(ev_out, 8) == ww.consts["WL_KEYBOARD_KEYMAP_FORMAT_XKB_V1"]
    assert get_u32_le(ev_out, 12) == wl.consts["MINIMAL_XKB_KEYMAP_LEN"]
    km_buf = [0] * 256
    km_n = wl.call("wl_write_minimal_xkb_keymap", [km_buf])
    assert km_n == wl.consts["MINIMAL_XKB_KEYMAP_LEN"]
    assert bytes(km_buf[:12]) == b"xkb_keymap {" and km_buf[km_n - 1] == 0

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(13, wl.consts["WL_SEAT_GET_POINTER"], [18]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_find_domain_pointer_obj", [srv, 1]).value == 18

    memfd_1 = StvStruct({"valid": True, "revoked": False, "domain_id": 1, "cap_id": 401, "backing_obj_id": 4001, "pool_paddr": 0x10000000, "pool_bytes": 65536, "gen_epoch": 1})
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [30, 65536]), opt_some(memfd_1), 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [40, 0, 40, 40, 160, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [41, 8192, 16, 16, 64, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [200]), opt_none, 10, 20, 299, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [201]), opt_none, 10, 20, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [202]), opt_none, 10, 20, 100, ev_out]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(15, ww.consts["WL_SUBCOMPOSITOR_GET_SUBSURFACE"], [301, 201, 200]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    sub_z = wl.call("wl_subsurface_z_order", [srv, 1, 201])
    assert sub_z.tag == "Some" and sub_z.value < bs.consts["Z_SPLIT_DIVIDER"] and sub_z.value < bs.consts["Z_SYSTEM_HUD"], f"subsurface z must stay < Z_SPLIT_DIVIDER: {sub_z}"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(301, ww.consts["WL_SUBSURFACE_SET_POSITION"], [5, 6]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    neg_pos = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(301, ww.consts["WL_SUBSURFACE_SET_POSITION"], [-20, 0]), opt_none, 0, 0, 100, ev_out])
    assert neg_pos.tag == "Err" and neg_pos.value.tag == "InvalidGeometry"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(15, ww.consts["WL_SUBCOMPOSITOR_GET_SUBSURFACE"], [302, 202, 200]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(302, ww.consts["WL_SUBSURFACE_PLACE_ABOVE"], [201]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    sub_z2 = wl.call("wl_subsurface_z_order", [srv, 1, 202])
    assert sub_z2.tag == "Some" and sub_z2.value < bs.consts["Z_SPLIT_DIVIDER"] and sub_z2.value < bs.consts["Z_SYSTEM_HUD"], f"place_above subsurface z must stay < 300: {sub_z2}"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(301, ww.consts["WL_SUBSURFACE_SET_SYNC"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(301, ww.consts["WL_SUBSURFACE_SET_DESYNC"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    self_cyc = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(15, ww.consts["WL_SUBCOMPOSITOR_GET_SUBSURFACE"], [303, 200, 200]), opt_none, 0, 0, 100, ev_out])
    assert self_cyc.tag == "Err" and self_cyc.value.tag == "InvalidGeometry", "self-subsurface cycle must fail"
    two_cyc = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(15, ww.consts["WL_SUBCOMPOSITOR_GET_SUBSURFACE"], [304, 200, 201]), opt_none, 0, 0, 100, ev_out])
    assert two_cyc.tag == "Err" and two_cyc.value.tag == "InvalidGeometry", "2-node subsurface cycle must fail"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(ww.consts["WL_DISPLAY_ID"], ww.consts["WL_DISPLAY_GET_REGISTRY"], [2]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_COMPOSITOR"], b"wl_c", 4, 10), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_SUBCOMPOSITOR"], b"wl_sc", 1, 15), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_SEAT"], b"wl_s", 5, 13), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_DATA_DEVICE_MANAGER"], b"wl_ddm", 3, 16), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [250]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    xd_sub = wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(15, ww.consts["WL_SUBCOMPOSITOR_GET_SUBSURFACE"], [305, 250, 200]), opt_none, 0, 0, 100, ev_out])
    assert xd_sub.tag == "Err", "cross-domain subsurface parent must fail"
    xd_sib = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(301, ww.consts["WL_SUBSURFACE_PLACE_ABOVE"], [250]), opt_none, 0, 0, 100, ev_out])
    assert xd_sib.tag == "Err", "cross-domain sibling place_above must fail"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(200, ww.consts["WL_SURFACE_ATTACH"], [40, 0, 0]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    c200 = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(200, ww.consts["WL_SURFACE_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert c200.tag == "Ok" and c200.value["committed"]
    s200_id = c200.value["committed_shell_surface_id"]
    assert bs.call("surface_z_order", [ws, s200_id]).value < bs.consts["Z_SPLIT_DIVIDER"]

    ping_ser = wl.call("wl_emit_xdg_ping", [srv, 1, 12, ev_out])
    assert ping_ser.tag == "Ok"
    assert get_u32_le(ev_out, 8) == ping_ser.value
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(12, ww.consts["XDG_WM_BASE_PONG"], [ping_ser.value]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(12, wl.consts["XDG_WM_BASE_GET_XDG_SURFACE"], [500, 200]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(500, ww.consts["XDG_SURFACE_SET_WINDOW_GEOMETRY"], [0, 0, 40, 40]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    bad_geom = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(500, ww.consts["XDG_SURFACE_SET_WINDOW_GEOMETRY"], [0, 0, 0, 40]), opt_none, 0, 0, 100, ev_out])
    assert bad_geom.tag == "Err" and bad_geom.value.tag == "InvalidGeometry"
    gt_res = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(500, wl.consts["XDG_SURFACE_GET_TOPLEVEL"], [501]), opt_none, 0, 0, 100, ev_out])
    assert gt_res.tag == "Ok" and gt_res.value["emitted_event_bytes"] == ww.consts["XDG_TOPLEVEL_CONFIGURE_BYTES"] + ww.consts["XDG_SURFACE_CONFIGURE_BYTES"]
    cfg_ser = get_u32_le(ev_out, ww.consts["XDG_TOPLEVEL_CONFIGURE_BYTES"] + 8)
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(500, ww.consts["XDG_SURFACE_ACK_CONFIGURE"], [cfg_ser]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_str_msg(501, ww.consts["XDG_TOPLEVEL_SET_TITLE"], b"Brace"), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_str_msg(501, ww.consts["XDG_TOPLEVEL_SET_APP_ID"], b"org.brace.app"), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_SET_MIN_SIZE"], [20, 20]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_SET_MAX_SIZE"], [64, 64]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    bad_minmax = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_SET_MIN_SIZE"], [100, 20]), opt_none, 0, 0, 100, ev_out])
    assert bad_minmax.tag == "Err" and bad_minmax.value.tag == "InvalidGeometry"
    assert wl.call("wl_emit_toplevel_close", [srv, 1, 501, ev_out]).value == ww.consts["XDG_TOPLEVEL_CLOSE_BYTES"]

    assert wl.call("wl_set_focus_surface", [srv, 1, 200]).tag == "Ok"
    assert bs.call("shell_set_focus", [ws, 1, s200_id]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(16, ww.consts["WL_DATA_DEVICE_MANAGER_CREATE_DATA_SOURCE"], [401]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(16, ww.consts["WL_DATA_DEVICE_MANAGER_GET_DATA_DEVICE"], [402, 13]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    for mime in (b"text/plain", b"text/html", b"image/png", b"application/octet-stream"):
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_str_msg(401, ww.consts["WL_DATA_SOURCE_OFFER"], mime), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_data_source_offer_count", [srv, 1, 401]).value == 4
    fifth_offer = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_str_msg(401, ww.consts["WL_DATA_SOURCE_OFFER"], b"text/csv"), opt_none, 0, 0, 100, ev_out])
    assert fifth_offer.tag == "Err" and fifth_offer.value.tag == "ObjectTableFull", "5th MIME offer must fail"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(402, ww.consts["WL_DATA_DEVICE_SET_SELECTION"], [401, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_data_device_selection", [srv, 1, 402]).value == 401

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(16, ww.consts["WL_DATA_DEVICE_MANAGER_CREATE_DATA_SOURCE"], [411]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(16, ww.consts["WL_DATA_DEVICE_MANAGER_GET_DATA_DEVICE"], [412, 13]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    unfocused_sel = wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(412, ww.consts["WL_DATA_DEVICE_SET_SELECTION"], [411, 2]), opt_none, 0, 0, 100, ev_out])
    assert unfocused_sel.tag == "Err" and unfocused_sel.value.tag == "SurfaceDomainMismatch", "unfocused domain must not set_selection"
    xd_sel = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(402, ww.consts["WL_DATA_DEVICE_SET_SELECTION"], [411, 3]), opt_none, 0, 0, 100, ev_out])
    assert xd_sel.tag == "Err" and xd_sel.value.tag == "SurfaceDomainMismatch", "cross-domain data_source must fail"

    wire_ptr = [0] * 64
    pev_mot = StvStruct({"kind": vi.consts["POINTER_MOTION"], "x_px": 25, "y_px": 35, "button": 0, "state": 0, "axis": 0, "value_24_8": 0, "timestamp_ns": 5000000})
    rp_mot = cb.call("route_virtio_pointer_to_wayland_with_hud", [ws, srv, pev_mot, False, 1, 1, wire_ptr])
    assert rp_mot.tag == "Ok" and rp_mot.value["wl_pointer_obj"] == 18
    assert rp_mot.value["local_x_24_8"] == (15 << 8) and rp_mot.value["local_y_24_8"] == (15 << 8)
    assert get_u32_le(wire_ptr, 0) == 18 and (get_u32_le(wire_ptr, 4) & 0xFFFF) == ww.consts["WL_POINTER_EVENT_MOTION"]

    pev_btn = StvStruct({"kind": vi.consts["POINTER_BUTTON"], "x_px": 25, "y_px": 35, "button": vi.consts["BTN_LEFT"], "state": 1, "axis": 0, "value_24_8": 0, "timestamp_ns": 6000000})
    rp_btn = cb.call("route_virtio_pointer_to_wayland_with_hud", [ws, srv, pev_btn, False, 1, 2, wire_ptr])
    assert rp_btn.tag == "Ok" and get_u32_le(wire_ptr, 16) == vi.consts["BTN_LEFT"] and get_u32_le(wire_ptr, 20) == 1

    pev_axis = StvStruct({"kind": vi.consts["POINTER_AXIS"], "x_px": 25, "y_px": 35, "button": 0, "state": 0, "axis": 0, "value_24_8": 3840, "timestamp_ns": 7000000})
    rp_axis = cb.call("route_virtio_pointer_to_wayland_with_hud", [ws, srv, pev_axis, False, 1, 3, wire_ptr])
    assert rp_axis.tag == "Ok" and get_u32_le(wire_ptr, 16) == 3840

    pev_frm = StvStruct({"kind": vi.consts["POINTER_FRAME"], "x_px": 0, "y_px": 0, "button": 0, "state": 0, "axis": 0, "value_24_8": 0, "timestamp_ns": 8000000})
    rp_frm = cb.call("route_virtio_pointer_to_wayland_with_hud", [ws, srv, pev_frm, False, 1, 4, wire_ptr])
    assert rp_frm.tag == "Ok" and rp_frm.value["wire_bytes"] == ww.consts["WL_POINTER_FRAME_BYTES"]

    assert cb.call("route_pointer_enter_leave", [ws, srv, 1, 200, True, 5, 256, 256, wire_ptr]).value == ww.consts["WL_POINTER_ENTER_BYTES"]
    assert cb.call("route_keyboard_enter_leave", [ws, srv, 1, 200, True, 6, wire_ptr]).value == ww.consts["WL_KEYBOARD_ENTER_BYTES"]
    assert cb.call("route_keyboard_modifiers", [ws, srv, 1, 7, 1, 0, 0, 0, wire_ptr]).value == ww.consts["WL_KEYBOARD_MODIFIERS_BYTES"]
    assert cb.call("route_keyboard_enter_leave", [ws, srv, 1, 200, False, 8, wire_ptr]).value == ww.consts["WL_KEYBOARD_LEAVE_BYTES"]

    ws_hud_p = bs.call("shell_init", [64, 64, 256])
    srv_hud_p = wl.call("wl_server_init", [])
    assert bs.call("register_domain", [ws_hud_p, 1, 9001, 1]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_msg(ww.consts["WL_DISPLAY_ID"], ww.consts["WL_DISPLAY_GET_REGISTRY"], [2]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_COMPOSITOR"], b"wl_c", 4, 10), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_SHM"], b"wl_s", 1, 11), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_SEAT"], b"wl_seat", 5, 13), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_msg(13, wl.consts["WL_SEAT_GET_POINTER"], [18]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [20]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [30, 65536]), opt_some(memfd_1), 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [40, 0, 64, 64, 256, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_msg(20, ww.consts["WL_SURFACE_ATTACH"], [40, 0, 0]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_msg(20, ww.consts["WL_SURFACE_COMMIT"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    pev_in_hud = StvStruct({"kind": vi.consts["POINTER_MOTION"], "x_px": 12, "y_px": 12, "button": 0, "state": 0, "axis": 0, "value_24_8": 0, "timestamp_ns": 9000000})
    rp_hud = cb.call("route_virtio_pointer_to_wayland_with_hud", [ws_hud_p, srv_hud_p, pev_in_hud, True, 1, 9, wire_ptr])
    assert rp_hud.tag == "Err" and rp_hud.value.tag == "UnauthorizedZLevel", "pointer inside privacy HUD must be blocked"

    bs.call("shell_set_private_space_lock", [ws_hud_p, True, 1])
    wl.call("wl_set_private_locked_domain", [srv_hud_p, 1])
    pev_below_hud = StvStruct({"kind": vi.consts["POINTER_MOTION"], "x_px": 12, "y_px": 40, "button": 0, "state": 0, "axis": 0, "value_24_8": 0, "timestamp_ns": 10000000})
    rp_locked = cb.call("route_virtio_pointer_to_wayland_with_hud", [ws_hud_p, srv_hud_p, pev_below_hud, False, 1, 10, wire_ptr])
    assert rp_locked.tag == "Err" and rp_locked.value.tag == "UnauthorizedCapability", "locked domain must reject pointer events"
    kev_locked = StvStruct({"ev_type": vi.consts["EV_KEY"], "code": 28, "value": 1})
    rk_locked = cb.call("route_virtio_key_to_wayland", [ws_hud_p, srv_hud_p, kev_locked, 12, 40, 0, 10, 50, wire_ptr])
    assert rk_locked.tag == "Err", "locked domain must reject key events"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_DATA_DEVICE_MANAGER"], b"wl_ddm", 3, 16), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_msg(16, ww.consts["WL_DATA_DEVICE_MANAGER_CREATE_DATA_SOURCE"], [421]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_msg(16, ww.consts["WL_DATA_DEVICE_MANAGER_GET_DATA_DEVICE"], [422, 13]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    dd_locked = wl.call("wl_dispatch_wire_msg", [srv_hud_p, ws_hud_p, 1, make_wl_msg(422, ww.consts["WL_DATA_DEVICE_SET_SELECTION"], [421, 11]), opt_none, 0, 0, 100, ev_out])
    assert dd_locked.tag == "Err" and dd_locked.value.tag == "SurfaceDomainMismatch", "locked domain must reject data_device.set_selection"

    run_wayland_adversarial_regression_tests(mods, ev_out, opt_none, opt_some)


def run_wayland_adversarial_regression_tests(mods, ev_out, opt_none, opt_some):
    bs = mods["brace_shell"]
    ww = mods["wayland_wire"]
    wl = mods["wl_shm"]
    cb = mods["compositor_blit"]
    vi = mods["virtio_input"]

    ws = bs.call("shell_init", [128, 128, 512])
    srv = wl.call("wl_server_init", [])
    assert bs.call("register_domain", [ws, 1, 9001, 1]).tag == "Ok"
    assert bs.call("register_domain", [ws, 2, 9002, 1]).tag == "Ok"

    for dom in (1, 2):
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_msg(ww.consts["WL_DISPLAY_ID"], ww.consts["WL_DISPLAY_GET_REGISTRY"], [2]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
        for gname, ver, nid in (
            (wl.consts["GLOBAL_NAME_WL_COMPOSITOR"], 4, 10),
            (wl.consts["GLOBAL_NAME_WL_SHM"], 1, 11),
            (wl.consts["GLOBAL_NAME_XDG_WM_BASE"], 2, 12),
            (wl.consts["GLOBAL_NAME_WL_SEAT"], 5, 13),
            (wl.consts["GLOBAL_NAME_WL_SUBCOMPOSITOR"], 1, 15),
            (wl.consts["GLOBAL_NAME_WL_DATA_DEVICE_MANAGER"], 3, 16),
        ):
            assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_bind_msg(2, gname, b"wl_g", ver, nid), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_msg(13, wl.consts["WL_SEAT_GET_KEYBOARD"], [17]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_msg(13, wl.consts["WL_SEAT_GET_POINTER"], [18]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    memfd_1 = StvStruct({"valid": True, "revoked": False, "domain_id": 1, "cap_id": 601, "backing_obj_id": 6001, "pool_paddr": 0x10000000, "pool_bytes": 65536, "gen_epoch": 1})
    memfd_2 = StvStruct({"valid": True, "revoked": False, "domain_id": 2, "cap_id": 602, "backing_obj_id": 6002, "pool_paddr": 0x10010000, "pool_bytes": 65536, "gen_epoch": 1})
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [30, 65536]), opt_some(memfd_1), 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [40, 0, 128, 128, 512, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [30, 65536]), opt_some(memfd_2), 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [40, 0, 32, 32, 128, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [200]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [250]), opt_none, 64, 64, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(200, ww.consts["WL_SURFACE_ATTACH"], [40, 0, 0]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(250, ww.consts["WL_SURFACE_ATTACH"], [40, 0, 0]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(12, wl.consts["XDG_WM_BASE_GET_XDG_SURFACE"], [500, 200]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    ser1 = get_u32_le(ev_out, 8)
    unacked_commit = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(200, ww.consts["WL_SURFACE_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert unacked_commit.tag == "Err" and unacked_commit.value.tag == "InvalidGeometry", "unacked xdg_surface commit must be rejected"
    for bogus_ser in (0, 0xDEADBEEF, ser1 + 1):
        bad_ack = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(500, ww.consts["XDG_SURFACE_ACK_CONFIGURE"], [bogus_ser]), opt_none, 0, 0, 100, ev_out])
        assert bad_ack.tag == "Err" and bad_ack.value.tag == "InvalidGeometry", f"bogus ack serial {bogus_ser} must be rejected"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(500, ww.consts["XDG_SURFACE_ACK_CONFIGURE"], [ser1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    c200 = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(200, ww.consts["WL_SURFACE_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert c200.tag == "Ok" and c200.value["committed"]
    s200_id = c200.value["committed_shell_surface_id"]

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(16, ww.consts["WL_DATA_DEVICE_MANAGER_CREATE_DATA_SOURCE"], [401]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(16, ww.consts["WL_DATA_DEVICE_MANAGER_GET_DATA_DEVICE"], [402, 13]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    offer_no_focus = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_str_msg(401, ww.consts["WL_DATA_SOURCE_OFFER"], b"text/plain"), opt_none, 0, 0, 100, ev_out])
    assert offer_no_focus.tag == "Err" and offer_no_focus.value.tag == "SurfaceDomainMismatch", "unfocused offer must fail when focused_domain==0"
    sel_no_focus = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(402, ww.consts["WL_DATA_DEVICE_SET_SELECTION"], [401, 1]), opt_none, 0, 0, 100, ev_out])
    assert sel_no_focus.tag == "Err" and sel_no_focus.value.tag == "SurfaceDomainMismatch", "set_selection must fail when focused_domain==0"
    drag_no_focus = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(402, ww.consts["WL_DATA_DEVICE_START_DRAG"], [401, 200, 0, 1]), opt_none, 0, 0, 100, ev_out])
    assert drag_no_focus.tag == "Err" and drag_no_focus.value.tag == "SurfaceDomainMismatch", "start_drag must fail when focused_domain==0"

    wire_buf = [0] * 64
    pf_ev = StvStruct({"kind": vi.consts["POINTER_FRAME"], "x_px": 0, "y_px": 0, "button": 0, "state": 0, "axis": 0, "value_24_8": 0, "timestamp_ns": 1000})
    assert cb.call("route_virtio_pointer_to_wayland_with_hud", [ws, srv, pf_ev, False, 1, 1, wire_buf]).tag == "Err", "POINTER_FRAME must fail when focused_domain==0"
    assert cb.call("route_pointer_enter_leave", [ws, srv, 1, 200, True, 1, 0, 0, wire_buf]).tag == "Err", "pointer enter must fail when focused_domain==0"
    assert cb.call("route_keyboard_enter_leave", [ws, srv, 1, 200, True, 1, wire_buf]).tag == "Err", "keyboard enter must fail when focused_domain==0"
    assert cb.call("route_keyboard_modifiers", [ws, srv, 1, 1, 1, 0, 0, 0, wire_buf]).tag == "Err", "modifiers must fail when focused_domain==0"

    assert wl.call("wl_set_focus_surface", [srv, 1, 200]).tag == "Ok"
    assert bs.call("shell_set_focus", [ws, 1, s200_id]).tag == "Ok"
    assert cb.call("route_virtio_pointer_to_wayland_with_hud", [ws, srv, pf_ev, False, 2, 1, wire_buf]).tag == "Err", "POINTER_FRAME must reject unfocused domain 2"
    assert cb.call("route_pointer_enter_leave", [ws, srv, 1, 250, True, 1, 0, 0, wire_buf]).tag == "Err", "pointer enter must reject domain 2 surface"
    assert cb.call("route_keyboard_enter_leave", [ws, srv, 1, 250, True, 1, wire_buf]).tag == "Err", "keyboard enter must reject domain 2 surface"
    assert cb.call("route_keyboard_enter_leave", [ws, srv, 1, 250, False, 1, wire_buf]).tag == "Err", "keyboard leave must reject domain 2 surface"

    kev = StvStruct({"ev_type": vi.consts["EV_KEY"], "code": 28, "value": 1})
    assert bs.call("shell_prev_privacy", [ws]) is False
    rk_hud = cb.call("route_virtio_key_to_wayland_with_hud", [ws, srv, kev, True, 90, 12, 0, 2, 20, wire_buf])
    assert rk_hud.tag == "Err" and rk_hud.value.tag == "UnauthorizedZLevel", "live hud_privacy_visible must suppress key inside HUD"
    assert cb.call("route_virtio_key_to_wayland_with_hud", [ws, srv, kev, False, 20, 40, 0, 3, 30, wire_buf]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(16, ww.consts["WL_DATA_DEVICE_MANAGER_CREATE_DATA_SOURCE"], [411]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    offer_unfocused = wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_str_msg(411, ww.consts["WL_DATA_SOURCE_OFFER"], b"text/plain"), opt_none, 0, 0, 100, ev_out])
    assert offer_unfocused.tag == "Err" and offer_unfocused.value.tag == "SurfaceDomainMismatch", "unfocused domain offer must be rejected"

    wl.call("wl_set_private_locked_domain", [srv, 1])
    bs.call("shell_set_private_space_lock", [ws, True, 1])
    offer_locked = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_str_msg(401, ww.consts["WL_DATA_SOURCE_OFFER"], b"text/plain"), opt_none, 0, 0, 100, ev_out])
    assert offer_locked.tag == "Err" and offer_locked.value.tag == "SurfaceDomainMismatch", "locked domain offer must be rejected"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [201]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(15, ww.consts["WL_SUBCOMPOSITOR_GET_SUBSURFACE"], [301, 201, 200]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(200, wl.consts["WL_SURFACE_DESTROY"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    orphaned_pos = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(301, ww.consts["WL_SUBSURFACE_SET_POSITION"], [1, 1]), opt_none, 0, 0, 100, ev_out])
    assert orphaned_pos.tag == "Err" and orphaned_pos.value.tag == "UnknownObject", "destroyed parent must invalidate child subsurface object"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [200]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    reattach_after_destroy = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(15, ww.consts["WL_SUBCOMPOSITOR_GET_SUBSURFACE"], [302, 201, 200]), opt_none, 0, 0, 100, ev_out])
    assert reattach_after_destroy.tag == "Ok", "detached child must be cleanly re-attachable after parent surface destroy"

    run_wayland_toolkit_opcode_tests(mods, ev_out, opt_none, opt_some)


def run_wayland_toolkit_opcode_tests(mods, ev_out, opt_none, opt_some):
    bs = mods["brace_shell"]
    ww = mods["wayland_wire"]
    wl = mods["wl_shm"]

    ws = bs.call("shell_init", [128, 128, 512])
    srv = wl.call("wl_server_init", [])
    assert bs.call("register_domain", [ws, 1, 9001, 1]).tag == "Ok"
    assert bs.call("register_domain", [ws, 2, 9002, 1]).tag == "Ok"

    for dom in (1, 2):
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_msg(ww.consts["WL_DISPLAY_ID"], ww.consts["WL_DISPLAY_GET_REGISTRY"], [2]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
        for gname, ver, nid in (
            (wl.consts["GLOBAL_NAME_WL_COMPOSITOR"], 4, 10),
            (wl.consts["GLOBAL_NAME_WL_SHM"], 1, 11),
            (wl.consts["GLOBAL_NAME_XDG_WM_BASE"], 2, 12),
            (wl.consts["GLOBAL_NAME_WL_SEAT"], 5, 13),
            (wl.consts["GLOBAL_NAME_WL_OUTPUT"], 3, 14),
        ):
            assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_bind_msg(2, gname, b"wl_g", ver, nid), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [20]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_REGION"], [60]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_REGION"], [61]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(60, ww.consts["WL_REGION_ADD"], [0, 0, 32, 32]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(60, ww.consts["WL_REGION_SUBTRACT"], [4, 4, 8, 8]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    bad_reg_add = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(60, ww.consts["WL_REGION_ADD"], [0, 0, -1, 10]), opt_none, 0, 0, 100, ev_out])
    assert bad_reg_add.tag == "Err" and bad_reg_add.value.tag == "InvalidGeometry"
    bad_reg_sub = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(60, ww.consts["WL_REGION_SUBTRACT"], [0, 0, 10, -2]), opt_none, 0, 0, 100, ev_out])
    assert bad_reg_sub.tag == "Err" and bad_reg_sub.value.tag == "InvalidGeometry"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_OPAQUE_REGION"], [60]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_INPUT_REGION"], [60]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    xd_opaque = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_OPAQUE_REGION"], [61]), opt_none, 0, 0, 100, ev_out])
    assert xd_opaque.tag == "Err" and xd_opaque.value.tag == "SurfaceDomainMismatch"
    xd_input = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_INPUT_REGION"], [61]), opt_none, 0, 0, 100, ev_out])
    assert xd_input.tag == "Err" and xd_input.value.tag == "SurfaceDomainMismatch"
    wrong_kind_reg = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_OPAQUE_REGION"], [13]), opt_none, 0, 0, 100, ev_out])
    assert wrong_kind_reg.tag == "Err" and wrong_kind_reg.value.tag == "SurfaceDomainMismatch"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(60, ww.consts["WL_REGION_DESTROY"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(60, ww.consts["WL_REGION_ADD"], [0, 0, 1, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Err"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_OPAQUE_REGION"], [0]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_BUFFER_TRANSFORM"], [0]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_BUFFER_TRANSFORM"], [7]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    bad_tr_lo = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_BUFFER_TRANSFORM"], [-1]), opt_none, 0, 0, 100, ev_out])
    assert bad_tr_lo.tag == "Err" and bad_tr_lo.value.tag == "InvalidGeometry"
    bad_tr_hi = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_BUFFER_TRANSFORM"], [8]), opt_none, 0, 0, 100, ev_out])
    assert bad_tr_hi.tag == "Err" and bad_tr_hi.value.tag == "InvalidGeometry"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_BUFFER_SCALE"], [1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_BUFFER_SCALE"], [8]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    bad_sc_lo = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_BUFFER_SCALE"], [0]), opt_none, 0, 0, 100, ev_out])
    assert bad_sc_lo.tag == "Err" and bad_sc_lo.value.tag == "InvalidGeometry"
    bad_sc_hi = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_SET_BUFFER_SCALE"], [9]), opt_none, 0, 0, 100, ev_out])
    assert bad_sc_hi.tag == "Err" and bad_sc_hi.value.tag == "InvalidGeometry"

    memfd_1 = StvStruct({"valid": True, "revoked": False, "domain_id": 1, "cap_id": 901, "backing_obj_id": 9001, "pool_paddr": 0x10000000, "pool_bytes": 65536, "gen_epoch": 1})
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(11, ww.consts["WL_SHM_CREATE_POOL"], [30, 65536]), opt_some(memfd_1), 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(30, ww.consts["WL_SHM_POOL_CREATE_BUFFER"], [40, 0, 32, 32, 128, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_ATTACH"], [40, 0, 0]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    bad_cb = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_FRAME"], [10]), opt_none, 0, 0, 100, ev_out])
    assert bad_cb.tag == "Err" and bad_cb.value.tag == "ObjectAlreadyExists"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_FRAME"], [700]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    cm1 = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert cm1.tag == "Ok" and cm1.value["committed"] and cm1.value["emitted_event_bytes"] == ww.consts["WL_CALLBACK_DONE_BYTES"]
    assert get_u32_le(ev_out, 0) == 700 and (get_u32_le(ev_out, 4) & 0xFFFF) == ww.consts["WL_CALLBACK_EVENT_DONE"]
    cb_ser1 = get_u32_le(ev_out, 8)
    cm2 = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert cm2.tag == "Ok" and cm2.value["emitted_event_bytes"] == 0, "pending_frame_cb_id must clear after commit"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_FRAME"], [701]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    cm3 = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(20, ww.consts["WL_SURFACE_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert cm3.tag == "Ok" and cm3.value["emitted_event_bytes"] == ww.consts["WL_CALLBACK_DONE_BYTES"]
    cb_ser2 = get_u32_le(ev_out, 8)
    assert cb_ser2 > cb_ser1, "frame callback serial must be strictly increasing"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(12, ww.consts["XDG_WM_BASE_CREATE_POSITIONER"], [80]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["XDG_POSITIONER_SET_SIZE"], [100, 50]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    bad_ps = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["XDG_POSITIONER_SET_SIZE"], [0, 50]), opt_none, 0, 0, 100, ev_out])
    assert bad_ps.tag == "Err" and bad_ps.value.tag == "InvalidGeometry"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["XDG_POSITIONER_SET_ANCHOR_RECT"], [0, 0, 0, 10]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    bad_ar = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["XDG_POSITIONER_SET_ANCHOR_RECT"], [0, 0, -4, 10]), opt_none, 0, 0, 100, ev_out])
    assert bad_ar.tag == "Err" and bad_ar.value.tag == "InvalidGeometry"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, 3, [1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, 6, [1, 2]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, 7, []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, 9, [42]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    trunc_pos = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, 3, []), opt_none, 0, 0, 100, ev_out])
    assert trunc_pos.tag == "Err" and trunc_pos.value.tag == "WireTruncated"
    bad_pos_op = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, 10, []), opt_none, 0, 0, 100, ev_out])
    assert bad_pos_op.tag == "Err" and bad_pos_op.value.tag == "UnsupportedOpcode"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["XDG_POSITIONER_DESTROY"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(12, wl.consts["XDG_WM_BASE_GET_XDG_SURFACE"], [500, 20]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(500, wl.consts["XDG_SURFACE_GET_TOPLEVEL"], [501]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_SHOW_WINDOW_MENU"], [13, 1, 10, 10]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_MOVE"], [13, 2]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_RESIZE"], [13, 3, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    bad_move_seat = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_MOVE"], [10, 2]), opt_none, 0, 0, 100, ev_out])
    assert bad_move_seat.tag == "Err" and bad_move_seat.value.tag == "SurfaceDomainMismatch"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(13, wl.consts["WL_SEAT_GET_TOUCH"], [19]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_RESIZE"], [19, 3, 1]), opt_none, 0, 0, 100, ev_out]).tag == "Err"

    prev_ser = srv["next_serial"]
    pair_len = ww.consts["XDG_TOPLEVEL_CONFIGURE_BYTES"] + ww.consts["XDG_SURFACE_CONFIGURE_BYTES"]
    mx_res = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_SET_MAXIMIZED"], []), opt_none, 0, 0, 100, ev_out])
    assert mx_res.tag == "Ok" and mx_res.value["emitted_event_bytes"] == pair_len
    assert get_u32_le(ev_out, ww.consts["XDG_TOPLEVEL_CONFIGURE_BYTES"] + 8) == prev_ser
    assert srv["next_serial"] == prev_ser + 1
    umx_res = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_UNSET_MAXIMIZED"], []), opt_none, 0, 0, 100, ev_out])
    assert umx_res.tag == "Ok" and umx_res.value["emitted_event_bytes"] == pair_len
    fs_res = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_SET_FULLSCREEN"], [14]), opt_none, 0, 0, 100, ev_out])
    assert fs_res.tag == "Ok" and fs_res.value["emitted_event_bytes"] == pair_len
    bad_fs = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_SET_FULLSCREEN"], [10]), opt_none, 0, 0, 100, ev_out])
    assert bad_fs.tag == "Err" and bad_fs.value.tag == "SurfaceDomainMismatch"
    ufs_res = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_UNSET_FULLSCREEN"], []), opt_none, 0, 0, 100, ev_out])
    assert ufs_res.tag == "Ok" and ufs_res.value["emitted_event_bytes"] == pair_len
    assert srv["next_serial"] == prev_ser + 4
    mn_res = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(501, ww.consts["XDG_TOPLEVEL_SET_MINIMIZED"], []), opt_none, 0, 0, 100, ev_out])
    assert mn_res.tag == "Ok" and mn_res.value["emitted_event_bytes"] == 0

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(19, ww.consts["WL_TOUCH_RELEASE"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(19, ww.consts["WL_TOUCH_RELEASE"], []), opt_none, 0, 0, 100, ev_out]).tag == "Err"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(13, ww.consts["WL_SEAT_RELEASE"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(13, ww.consts["WL_SEAT_RELEASE"], []), opt_none, 0, 0, 100, ev_out]).tag == "Err"

    tiny_km = [0] * 32
    km_err = wl.call("wl_write_minimal_xkb_keymap_checked", [tiny_km])
    assert km_err.tag == "Err" and km_err.value.tag == "EventBufferTooSmall"
    full_km = [0] * 256
    km_ok = wl.call("wl_write_minimal_xkb_keymap_checked", [full_km])
    assert km_ok.tag == "Ok" and km_ok.value == wl.consts["MINIMAL_XKB_KEYMAP_LEN"]
    assert bytes(full_km[:12]) == b"xkb_keymap {" and full_km[km_ok.value - 1] == 0

    run_text_input_and_atomic_scanout_tests(mods, ev_out, opt_none, opt_some)


def run_text_input_and_atomic_scanout_tests(mods, ev_out, opt_none, opt_some):
    bs = mods["brace_shell"]
    ww = mods["wayland_wire"]
    wl = mods["wl_shm"]
    cb = mods["compositor_blit"]

    ws = bs.call("shell_init", [128, 128, 512])
    srv = wl.call("wl_server_init", [])
    assert bs.call("register_domain", [ws, 1, 9001, 1]).tag == "Ok"
    assert bs.call("register_domain", [ws, 2, 9002, 1]).tag == "Ok"

    for dom in (1, 2):
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_msg(ww.consts["WL_DISPLAY_ID"], ww.consts["WL_DISPLAY_GET_REGISTRY"], [2]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_COMPOSITOR"], b"wl_compositor", 4, 10), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_SEAT"], b"wl_seat", 5, 13), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_ZWP_TEXT_INPUT_MANAGER_V3"], b"zwp_text_input_manager_v3", 1, 17), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
        assert wl.call("wl_dispatch_wire_msg", [srv, ws, dom, make_wl_msg(10, ww.consts["WL_COMPOSITOR_CREATE_SURFACE"], [20]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_bind_msg(2, wl.consts["GLOBAL_NAME_WL_SEAT"], b"wl_seat", 5, 99), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    xd_seat = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(17, ww.consts["ZWP_TEXT_INPUT_MANAGER_V3_GET_TEXT_INPUT"], [80, 99]), opt_none, 0, 0, 100, ev_out])
    assert xd_seat.tag == "Err" and xd_seat.value.tag == "SurfaceDomainMismatch", f"cross-domain seat must fail: {xd_seat}"
    wrong_seat_kind = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(17, ww.consts["ZWP_TEXT_INPUT_MANAGER_V3_GET_TEXT_INPUT"], [80, 10]), opt_none, 0, 0, 100, ev_out])
    assert wrong_seat_kind.tag == "Err" and wrong_seat_kind.value.tag == "SurfaceDomainMismatch", f"non-seat object must fail: {wrong_seat_kind}"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(17, ww.consts["ZWP_TEXT_INPUT_MANAGER_V3_GET_TEXT_INPUT"], [80, 13]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(17, ww.consts["ZWP_TEXT_INPUT_MANAGER_V3_GET_TEXT_INPUT"], [81, 13]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    def make_surrounding_msg(obj_id, text_bytes, cursor, anchor, override_str_len=None):
        raw = text_bytes + b"\x00"
        pad = (4 - (len(raw) & 3)) & 3
        padded = raw + (b"\x00" * pad)
        slen = len(raw) if override_str_len is None else override_str_len
        payload = struct_u32(slen) + padded + struct_u32(cursor & 0xFFFFFFFF) + struct_u32(anchor & 0xFFFFFFFF)
        size = 8 + len(payload)
        hdr = struct_u32(obj_id) + struct_u32(((size & 0xFFFF) << 16) | ww.consts["ZWP_TEXT_INPUT_V3_SET_SURROUNDING_TEXT"])
        return list(hdr + payload)

    def struct_u32(v):
        return bytes((v & 0xFF, (v >> 8) & 0xFF, (v >> 16) & 0xFF, (v >> 24) & 0xFF))

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_surrounding_msg(80, b"https://a", 9, 9), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    bad_surr = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_surrounding_msg(80, b"hi", 1, 1, override_str_len=64), opt_none, 0, 0, 100, ev_out])
    assert bad_surr.tag == "Err" and bad_surr.value.tag == "WireTruncated"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["ZWP_TEXT_INPUT_V3_SET_TEXT_CHANGE_CAUSE"], [1]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["ZWP_TEXT_INPUT_V3_SET_TEXT_CHANGE_CAUSE"], [1, 2]), opt_none, 0, 0, 100, ev_out]).tag == "Err"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["ZWP_TEXT_INPUT_V3_SET_CONTENT_TYPE"], [0, ww.consts["ZWP_TEXT_INPUT_V3_PURPOSE_URL"]]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["ZWP_TEXT_INPUT_V3_SET_CONTENT_TYPE"], [0]), opt_none, 0, 0, 100, ev_out]).tag == "Err"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["ZWP_TEXT_INPUT_V3_SET_CURSOR_RECTANGLE"], [4, 8, 2, 16]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    bad_cur = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["ZWP_TEXT_INPUT_V3_SET_CURSOR_RECTANGLE"], [4, 8, -1, 16]), opt_none, 0, 0, 100, ev_out])
    assert bad_cur.tag == "Err" and bad_cur.value.tag == "InvalidGeometry"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["ZWP_TEXT_INPUT_V3_ENABLE"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    unfocused_commit = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["ZWP_TEXT_INPUT_V3_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert unfocused_commit.tag == "Err" and unfocused_commit.value.tag == "SurfaceDomainMismatch", "unfocused text_input commit must fail"
    assert srv["ime_osk_requested"] is False

    assert wl.call("wl_set_focus_surface", [srv, 1, 20]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(81, ww.consts["ZWP_TEXT_INPUT_V3_ENABLE"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    other_dom_commit = wl.call("wl_dispatch_wire_msg", [srv, ws, 2, make_wl_msg(81, ww.consts["ZWP_TEXT_INPUT_V3_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert other_dom_commit.tag == "Err" and other_dom_commit.value.tag == "SurfaceDomainMismatch", "unfocused domain 2 text_input commit must fail"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["ZWP_TEXT_INPUT_V3_COMMIT"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert srv["ime_osk_requested"] is True
    assert srv["ime_active_domain_id"] == 1 and srv["ime_active_obj_id"] == 80
    assert wl.call("wl_ime_content_purpose", [srv]) == ww.consts["ZWP_TEXT_INPUT_V3_PURPOSE_URL"]
    assert wl.call("wl_ime_osk_effective_visible", [srv, ws, False]) is True
    assert wl.call("wl_ime_osk_effective_visible", [srv, ws, True]) is False, "permission sheet must suppress IME OSK"

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(80, ww.consts["ZWP_TEXT_INPUT_V3_DESTROY"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert srv["ime_osk_requested"] is False
    assert wl.call("wl_ime_osk_effective_visible", [srv, ws, False]) is False, "destroy must auto-hide IME OSK"
    assert wl.call("wl_ime_content_purpose", [srv]) == 0

    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(17, ww.consts["ZWP_TEXT_INPUT_MANAGER_V3_GET_TEXT_INPUT"], [82, 13]), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(82, ww.consts["ZWP_TEXT_INPUT_V3_ENABLE"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(82, ww.consts["ZWP_TEXT_INPUT_V3_COMMIT"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_ime_osk_effective_visible", [srv, ws, False]) is True
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(82, ww.consts["ZWP_TEXT_INPUT_V3_DISABLE"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(82, ww.consts["ZWP_TEXT_INPUT_V3_COMMIT"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert srv["ime_osk_requested"] is False and wl.call("wl_ime_osk_effective_visible", [srv, ws, False]) is False
    bs.call("shell_set_private_space_lock", [ws, True, 1])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(82, ww.consts["ZWP_TEXT_INPUT_V3_ENABLE"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    locked_commit_shell = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(82, ww.consts["ZWP_TEXT_INPUT_V3_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert locked_commit_shell.tag == "Err" and locked_commit_shell.value.tag == "SurfaceDomainMismatch", "shell-locked domain must reject text_input commit"
    bs.call("shell_set_private_space_lock", [ws, False, 0])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(82, ww.consts["ZWP_TEXT_INPUT_V3_COMMIT"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"
    assert wl.call("wl_ime_osk_effective_visible", [srv, ws, False]) is True
    wl.call("wl_set_private_locked_domain", [srv, 1])
    assert srv["ime_osk_requested"] is False and wl.call("wl_ime_osk_effective_visible", [srv, ws, False]) is False
    bs.call("shell_set_private_space_lock", [ws, True, 1])
    locked_commit = wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(82, ww.consts["ZWP_TEXT_INPUT_V3_COMMIT"], []), opt_none, 0, 0, 100, ev_out])
    assert locked_commit.tag == "Err" and locked_commit.value.tag == "SurfaceDomainMismatch"
    wl.call("wl_clear_ime_osk_request", [srv])
    assert wl.call("wl_dispatch_wire_msg", [srv, ws, 1, make_wl_msg(17, ww.consts["ZWP_TEXT_INPUT_MANAGER_V3_DESTROY"], []), opt_none, 0, 0, 100, ev_out]).tag == "Ok"

    backbuf = [0xAA112233, 0xFF445566, 0x12778899, 0x00ABCDEF]
    scanout_fb = [0x00010101, 0x00020202, 0x00030303, 0x00040404]
    prior = list(scanout_fb)
    unsealed_frame = StvStruct({
        "bg_rendered": True,
        "surfaces_composited": True,
        "osk_considered": True,
        "hud_z1000_sealed": False,
        "pixel_count": 4,
    })
    rej_unsealed = cb.call("present_atomic_backbuffer", [unsealed_frame, backbuf, scanout_fb])
    assert rej_unsealed.tag == "Err" and rej_unsealed.value.tag == "UnauthorizedZLevel", "unsealed HUD must fail atomic present"
    assert scanout_fb == prior, "failed atomic present must not mutate scanout_fb"

    short_frame = StvStruct({
        "bg_rendered": True,
        "surfaces_composited": True,
        "osk_considered": True,
        "hud_z1000_sealed": True,
        "pixel_count": 8,
    })
    rej_short = cb.call("present_atomic_backbuffer", [short_frame, backbuf, scanout_fb])
    assert rej_short.tag == "Err" and rej_short.value.tag == "InvalidGeometry"
    assert scanout_fb == prior

    sealed_frame = StvStruct({
        "bg_rendered": True,
        "surfaces_composited": True,
        "osk_considered": True,
        "hud_z1000_sealed": True,
        "pixel_count": 4,
    })
    ok_present = cb.call("present_atomic_backbuffer", [sealed_frame, backbuf, scanout_fb])
    assert ok_present.tag == "Ok" and ok_present.value == 4
    assert scanout_fb == [0x00112233, 0x00445566, 0x00778899, 0x00ABCDEF]


MUTANTS = [
    (
        "M1_bypass_non_system_z_guard",
        "wl_shm",
        "    if domain_id != 0u32 {\n        if requested_z >= brace_shell.Z_SYSTEM_HUD || requested_z >= brace_shell.Z_SPLIT_DIVIDER {\n            return Result.Err(WlShmError.UnauthorizedZLevel);\n        }\n    }",
        "    if false {\n        if requested_z >= brace_shell.Z_SYSTEM_HUD || requested_z >= brace_shell.Z_SPLIT_DIVIDER {\n            return Result.Err(WlShmError.UnauthorizedZLevel);\n        }\n    }",
    ),
    (
        "M2_bypass_shm_overflow_guard",
        "wl_shm",
        "    if w64 > (U32_MAX_U64 / 4u64) {\n        return Result.Err(WlShmError.IntegerOverflow);\n    }\n    let min_stride64: u64 = w64 * 4u64;\n    if h64 > (U32_MAX_U64 / min_stride64) {\n        return Result.Err(WlShmError.IntegerOverflow);\n    }\n    if h64 > (U32_MAX_U64 / s64) {\n        return Result.Err(WlShmError.IntegerOverflow);\n    }\n    let slice_bytes: u64 = h64 * s64;\n    if off64 > U32_MAX_U64 - slice_bytes {\n        return Result.Err(WlShmError.IntegerOverflow);\n    }\n    if off64 > U64_MAX - slice_bytes {\n        return Result.Err(WlShmError.IntegerOverflow);\n    }",
        "    let slice_bytes: u64 = h64 * s64;\n    if false {\n        return Result.Err(WlShmError.IntegerOverflow);\n    }",
    ),
    (
        "M3_bypass_shm_oob_guard",
        "wl_shm",
        "    if off64 + slice_bytes > pool.pool_bytes {\n        return Result.Err(WlShmError.SliceOutOfBounds);\n    }",
        "    if false {\n        return Result.Err(WlShmError.SliceOutOfBounds);\n    }",
    ),
    (
        "M4_bypass_cross_domain_memfd_guard",
        "wl_shm",
        "    if memfd.domain_id != caller_domain_id {\n        return Result.Err(WlShmError.CrossDomainMemfdDenied);\n    }",
        "    if false {\n        return Result.Err(WlShmError.CrossDomainMemfdDenied);\n    }",
    ),
    (
        "M5_bypass_revoked_memfd_guard",
        "wl_shm",
        "    if !memfd.valid || memfd.revoked {\n        return Result.Err(WlShmError.MemfdExpiredOrRevoked);\n    }",
        "    if false {\n        return Result.Err(WlShmError.MemfdExpiredOrRevoked);\n    }",
    ),
    (
        "M6_bypass_occlusion_check",
        "compositor_blit",
        "                    if higher && rects_overlap_u32(\n                        target.x,\n                        target.y,\n                        target.width,\n                        target.height,\n                        other.x,\n                        other.y,\n                        other.width,\n                        other.height,\n                    ) {\n                        return false;\n                    }",
        "                    if false {\n                        return false;\n                    }",
    ),
    (
        "M7_bypass_touch_z_priority",
        "compositor_blit",
        "                        if !found || s.z_order > best.z_order {\n                            found = true;\n                            best = s;\n                            tie_cross_domain = false;",
        "                        if !found || s.z_order < best.z_order {\n                            found = true;\n                            best = s;\n                            tie_cross_domain = false;",
    ),
    (
        "M8_bypass_pool_revocation_cleanup",
        "wl_shm",
        "        if srv.pools[i].active && srv.pools[i].domain_id == domain_id && srv.pools[i].cap_id == cap_id {\n            srv.pools[i].revoked = true;\n            srv.pools[i].active = false;\n            srv.pools[i].buffer_refcount = 0u32;\n            srv.pools[i].wire_binding.active = false;",
        "        if false {",
    ),
    (
        "M9_pool_destroy_breaks_live_buffer",
        "wl_shm",
        "    if srv.pools[p_idx].buffer_refcount == 0u32 {\n        srv.pools[p_idx] = empty_shm_pool();\n    } else {\n        srv.pools[p_idx].destroyed_by_client = true;\n        srv.pools[p_idx].wire_binding.active = false;\n    }",
        "    srv.pools[p_idx].active = false;\n    srv.pools[p_idx].revoked = true;",
    ),
    (
        "M10_pool_resize_ignores_shrink",
        "wl_shm",
        "    srv.pools[p_idx].pool_bytes = new_bytes;\n    srv.pools[p_idx].wire_binding.byte_len = new_bytes;",
        "    srv.pools[p_idx].wire_binding.byte_len = new_bytes;",
    ),
    (
        "M11_pool_resize_allows_shrink_below_active_buffer",
        "wl_shm",
        "                if end_bytes > new_bytes {\n                    return Result.Err(WlShmError.SliceOutOfBounds);\n                }",
        "                if false {\n                    return Result.Err(WlShmError.SliceOutOfBounds);\n                }",
    ),
    (
        "M12_surface_destroy_leaks_slot",
        "wl_shm",
        "    if shell_id != 0u32 {\n        let _ = brace_shell.destroy_surface(ws, domain_id, shell_id);\n    }\n    srv.surfaces[s_idx] = empty_wl_surface();",
        "    if shell_id != 0u32 {\n        let _ = brace_shell.destroy_surface(ws, domain_id, shell_id);\n    }",
    ),
    (
        "M13_direct_scanout_ignores_system_overlay",
        "brace_shell",
        "if has_top && !top_tie && !has_system_overlay {",
        "if has_top && !top_tie {",
    ),
    (
        "M14_touch_passes_through_privacy_hud",
        "compositor_blit",
        "    if eff_hud && top.z_order <= brace_shell.Z_SYSTEM_HUD && point_in_privacy_hud(ws, ev.x_px, ev.y_px) {\n        return Result.Err(brace_shell.ShellError.UnauthorizedZLevel);\n    }",
        "    if false {\n        return Result.Err(brace_shell.ShellError.UnauthorizedZLevel);\n    }",
    ),
    (
        "M15_compositor_allows_non_system_z300",
        "compositor",
        "    if domain_id != 0u32 && z_order >= 300u32 {\n        return Result.Err(ring_proto.UiProtoError.InvalidHandle);\n    }",
        "    if false {\n        return Result.Err(ring_proto.UiProtoError.InvalidHandle);\n    }",
    ),
    (
        "M16_compositor_allows_equal_z_cross_domain_touch",
        "compositor",
        "                    if s.domain_id != best_domain {\n                        tie_cross_domain = true;\n                    }",
        "                    if false {\n                        tie_cross_domain = true;\n                    }",
    ),
    (
        "M17_secure_hud_allows_app_z600",
        "secure_hud",
        "    if requested_z < Z_SPLIT_DIVIDER {\n        return Result.Ok(requested_z);\n    }",
        "    if requested_z < Z_SYSTEM_HUD {\n        return Result.Ok(requested_z);\n    }",
    ),
    (
        "M18_airplane_bypasses_kill_switch",
        "secure_hud",
        "            QuickTileKind.Airplane => {\n                is_airplane = true;\n            }",
        "            QuickTileKind.Airplane => {\n                is_airplane = false;\n            }",
    ),
    (
        "M19_shell_nav_ignores_stack_gen_toctou",
        "shell_nav",
        "    if live_nav.stack_gen != sess.preview_start_gen {\n        return live_nav;\n    }",
        "    if false {\n        return live_nav;\n    }",
    ),
    (
        "M20_shell_touch_allows_cross_domain_tie",
        "compositor_blit",
        "                        } else if s.z_order == best.z_order {\n                            if s.domain_id != best.domain_id {\n                                tie_cross_domain = true;\n                            } else if s.surface_id > best.surface_id {",
        "                        } else if s.z_order == best.z_order {\n                            if false {\n                                tie_cross_domain = true;\n                            } else if s.surface_id > best.surface_id {",
    ),
    (
        "M21_bypass_subsurface_z_clamp",
        "wl_shm",
        "        if raw >= (brace_shell.Z_SPLIT_DIVIDER as i64) {\n            return WL_SUBSURFACE_Z_MAX;\n        }",
        "        if false {\n            return WL_SUBSURFACE_Z_MAX;\n        }",
    ),
    (
        "M22_bypass_subsurface_cycle_check",
        "wl_shm",
        "                if !check_subsurface_acyclic(srv, domain_id, child_surf_id, parent_surf_id) {\n                    return Result.Err(WlShmError.InvalidGeometry);\n                }",
        "                if false {\n                    return Result.Err(WlShmError.InvalidGeometry);\n                }",
    ),
    (
        "M23_bypass_data_device_focus_gate",
        "wl_shm",
        "                if srv.focused_domain_id == 0u32 || srv.focused_domain_id != domain_id {\n                    return Result.Err(WlShmError.SurfaceDomainMismatch);\n                }",
        "                if false {\n                    return Result.Err(WlShmError.SurfaceDomainMismatch);\n                }",
    ),
    (
        "M24_bypass_pointer_privacy_hud",
        "compositor_blit",
        "    if eff_hud && top.z_order <= brace_shell.Z_SYSTEM_HUD && point_in_privacy_hud(ws, ev.x_px, ev.y_px) {\n        return Result.Err(brace_shell.ShellError.UnauthorizedZLevel);\n    }\n    if brace_shell.shell_is_domain_locked(ws, top.domain_id) {",
        "    if false {\n        return Result.Err(brace_shell.ShellError.UnauthorizedZLevel);\n    }\n    if brace_shell.shell_is_domain_locked(ws, top.domain_id) {",
    ),
    (
        "M25_bypass_pointer_private_lock",
        "compositor_blit",
        "    if eff_hud && top.z_order <= brace_shell.Z_SYSTEM_HUD && point_in_privacy_hud(ws, ev.x_px, ev.y_px) {\n        return Result.Err(brace_shell.ShellError.UnauthorizedZLevel);\n    }\n    if brace_shell.shell_is_domain_locked(ws, top.domain_id) {\n        return Result.Err(brace_shell.ShellError.UnauthorizedCapability);\n    }",
        "    if eff_hud && top.z_order <= brace_shell.Z_SYSTEM_HUD && point_in_privacy_hud(ws, ev.x_px, ev.y_px) {\n        return Result.Err(brace_shell.ShellError.UnauthorizedZLevel);\n    }\n    if false {\n        return Result.Err(brace_shell.ShellError.UnauthorizedCapability);\n    }",
    ),
    (
        "M26_bypass_region_domain_check",
        "wl_shm",
        "fn verify_optional_domain_region(\n    srv: &WlShmServerState,\n    domain_id: u32,\n    region_id: u32,\n) -> Result<(), WlShmError> {\n    if region_id == 0u32 {\n        return Result.Ok(());\n    }\n    let Option.Some(reg_idx) = find_wl_obj_slot(srv, domain_id, region_id) else {\n        return Result.Err(WlShmError.SurfaceDomainMismatch);\n    };",
        "fn verify_optional_domain_region(\n    srv: &WlShmServerState,\n    domain_id: u32,\n    region_id: u32,\n) -> Result<(), WlShmError> {\n    return Result.Ok(());\n    let Option.Some(reg_idx) = find_wl_obj_slot(srv, domain_id, region_id) else {\n        return Result.Err(WlShmError.SurfaceDomainMismatch);\n    };",
    ),
    (
        "M27_bypass_frame_cb_clear_on_commit",
        "wl_shm",
        "                                    srv.surfaces[s_idx].pending_frame_cb_id = 0u32;",
        "                                    srv.surfaces[s_idx].pending_frame_cb_id = cb_id;",
    ),
    (
        "M28_bypass_surface_scale_bounds",
        "wl_shm",
        "                if scale < 1i32 || scale > 8i32 {\n                    return Result.Err(WlShmError.InvalidGeometry);\n                }",
        "                if false {\n                    return Result.Err(WlShmError.InvalidGeometry);\n                }",
    ),
    (
        "M29_bypass_toplevel_seat_domain_check",
        "wl_shm",
        "fn verify_domain_seat(\n    srv: &WlShmServerState,\n    domain_id: u32,\n    seat_id: u32,\n) -> Result<(), WlShmError> {\n    let Option.Some(seat_idx) = find_wl_obj_slot(srv, domain_id, seat_id) else {\n        return Result.Err(WlShmError.SurfaceDomainMismatch);\n    };",
        "fn verify_domain_seat(\n    srv: &WlShmServerState,\n    domain_id: u32,\n    seat_id: u32,\n) -> Result<(), WlShmError> {\n    return Result.Ok(());\n    let Option.Some(seat_idx) = find_wl_obj_slot(srv, domain_id, seat_id) else {\n        return Result.Err(WlShmError.SurfaceDomainMismatch);\n    };",
    ),
    (
        "M30_bypass_positioner_size_validation",
        "wl_shm",
        "                if pw <= 0i32 || ph <= 0i32 {\n                    return Result.Err(WlShmError.InvalidGeometry);\n                }",
        "                if false {\n                    return Result.Err(WlShmError.InvalidGeometry);\n                }",
    ),
    (
        "M31_bypass_text_input_seat_check",
        "wl_shm",
        "                let new_id = read_u32_wire(msg, 8usize, msg_len)?;\n                let seat_id = read_u32_wire(msg, 12usize, msg_len)?;\n                verify_domain_seat(srv, domain_id, seat_id)?;",
        "                let new_id = read_u32_wire(msg, 8usize, msg_len)?;\n                let seat_id = read_u32_wire(msg, 12usize, msg_len)?;",
    ),
    (
        "M32_bypass_text_input_focus_check",
        "wl_shm",
        "                if srv.focused_domain_id == 0u32 || srv.focused_domain_id != domain_id {\n                    return Result.Err(WlShmError.SurfaceDomainMismatch);\n                }\n                if srv.text_inputs[ti_idx].has_pending_toggle {",
        "                if false {\n                    return Result.Err(WlShmError.SurfaceDomainMismatch);\n                }\n                if srv.text_inputs[ti_idx].has_pending_toggle {",
    ),
    (
        "M33_bypass_ime_permission_sheet_suppression",
        "wl_shm",
        "pub fn wl_ime_osk_effective_visible(\n    srv: &WlShmServerState,\n    ws: &brace_shell.ShellWorkspace,\n    show_permission_sheet: bool,\n) -> bool {\n    if show_permission_sheet {\n        return false;\n    }",
        "pub fn wl_ime_osk_effective_visible(\n    srv: &WlShmServerState,\n    ws: &brace_shell.ShellWorkspace,\n    show_permission_sheet: bool,\n) -> bool {\n    if false {\n        return false;\n    }",
    ),
    (
        "M34_bypass_text_input_destroy_clear",
        "wl_shm",
        "            if hdr.opcode == wayland_wire.ZWP_TEXT_INPUT_V3_DESTROY {\n                if srv.ime_active_domain_id == domain_id && srv.ime_active_obj_id == hdr.object_id {\n                    wl_clear_ime_osk_request(srv);\n                }",
        "            if hdr.opcode == wayland_wire.ZWP_TEXT_INPUT_V3_DESTROY {\n                if false {\n                    wl_clear_ime_osk_request(srv);\n                }",
    ),
    (
        "M35_bypass_scanout_hud_sealed_check",
        "compositor_blit",
        "    if !(gate.bg_rendered && gate.surfaces_composited && gate.osk_considered && gate.hud_z1000_sealed) {\n        return Result.Err(brace_shell.ShellError.UnauthorizedZLevel);\n    }",
        "    if !(gate.bg_rendered && gate.surfaces_composited && gate.osk_considered) {\n        return Result.Err(brace_shell.ShellError.UnauthorizedZLevel);\n    }",
    ),
    (
        "M36_bypass_text_input_commit_lock_check",
        "wl_shm",
        "            } else if hdr.opcode == wayland_wire.ZWP_TEXT_INPUT_V3_COMMIT {\n                if domain_id != 0u32 && (domain_id == srv.private_locked_domain || brace_shell.shell_is_domain_locked(ws, domain_id)) {\n                    return Result.Err(WlShmError.SurfaceDomainMismatch);\n                }",
        "            } else if hdr.opcode == wayland_wire.ZWP_TEXT_INPUT_V3_COMMIT {\n                if false {\n                    return Result.Err(WlShmError.SurfaceDomainMismatch);\n                }",
    ),
]


def main():
    base_mods = compile_stack()
    run_oracle_suite(base_mods)

    src_map = {
        "brace_shell": BRACE_SHELL_STV.read_text(encoding="utf-8"),
        "wl_shm": WL_SHM_STV.read_text(encoding="utf-8"),
        "compositor_blit": COMPOSITOR_BLIT_STV.read_text(encoding="utf-8"),
        "compositor": COMPOSITOR_STV.read_text(encoding="utf-8"),
        "gfx2d": GFX2D_STV.read_text(encoding="utf-8"),
        "icons": ICONS_STV.read_text(encoding="utf-8"),
        "secure_hud": SECURE_HUD_STV.read_text(encoding="utf-8"),
        "shell_nav": SHELL_NAV_STV.read_text(encoding="utf-8"),
    }

    killed = 0
    for name, target_mod, orig, mut in MUTANTS:
        orig_src = src_map.get(target_mod)
        if orig_src is None:
            raise RuntimeError(f"unknown mutant target {target_mod}")
        if orig not in orig_src:
            raise RuntimeError(f"mutant anchor missing for {name}")
        kw = {f"{target_mod}_src": orig_src.replace(orig, mut, 1)}
        mods = compile_stack(**kw)

        survived = False
        try:
            run_oracle_suite(mods)
            survived = True
        except AssertionError:
            killed += 1
        if survived:
            raise RuntimeError(f"mutant SURVIVED: {name}")

    print(f"verify_wayland_shell_mutants: baseline=PASS mutants_killed={killed}/{len(MUTANTS)} PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
