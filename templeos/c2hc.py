#!/usr/bin/env python3
"""Translates the C of nanoFahr's VM into HolyC, for TempleOS, which has no C compiler.

    python3 templeos/c2hc.py            writes templeos/NfVm.HC
    python3 templeos/c2hc.py --check    fails if templeos/NfVm.HC is not what the C translates to

The input is web/nf_vm.h, web/nf_vm.c, tools/nf_file.h and tools/nf_file.c. They are written in a plain subset of C: no side
effects inside expressions, each memory access in a statement of its own, no ternaries, no loops but while. This translates that
subset and refuses anything outside it, naming the line, so a change to the C either comes through or stops the build.

Where HolyC and C differ, and what is done about it:

  Precedence.   HolyC binds & | ^ tighter than + and -, and << >> tighter than *. Every operand that is itself a binary
                expression is parenthesised, so C's grouping is kept whatever HolyC's would be.
  Signedness.   HolyC compares, divides and shifts right as unsigned when either operand is unsigned; C goes by the operands'
                common type after promotion, and by the left operand alone for a shift. Where the two could differ, the
                operands are cast, postfix as HolyC writes it, to I64 or U64.
  Width.        HolyC computes in 64 bits. C's casts to narrower unsigned types become masks, and to int32_t a sign
                extension, NfSx32. Arithmetic in 32-bit unsigned whose result could reach a comparison, a division, a shift
                right or a wider type without being truncated first is refused: in C it would wrap, in HolyC not.
  Casts.        A HolyC cast reinterprets bits; it does not convert. So a conversion between an integer and a double, or a
                double and a float, is a call to NfFloat.HC, never a cast.
  Floats.       HolyC's F64 arithmetic is the x87's, at 64-bit precision, which rounds twice. Every +, -, * and / on doubles
                becomes a call to NfFloat.HC's SSE2 functions, which round once, as IEEE 754 and C on x86-64 do. HolyC has no
                32-bit float: a float is its bits, in a U32.
  Scope.        HolyC has no block scope. Every local is declared once, at the top of its function; an initialiser becomes an
                assignment where the declaration was.
  Types.        HolyC has no typedef or enum. Structs become classes, enums #defines, and a function pointer type is
                written out at each use; a call through one is (*f)(...).
  Names.        A C name that is a HolyC keyword, or a TempleOS #define, gets a trailing underscore.
  $             starts a DolDoc command in a HolyC file, so it is doubled in comments.
"""
import argparse
import os
import re
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
SOURCES = ["web/nf_vm.h", "web/nf_vm.c", "tools/nf_file.h", "tools/nf_file.c"]
OUT = "templeos/NfVm.HC"

# Functions the C takes from elsewhere, and what provides them here.
EXTERNS = {"nf_sqrt_raw": "NfFSqrt"}

# HolyC's keywords (Compiler/CompilerA.HH) and the lower-case #defines of TempleOS's own headers: a C name equal to one of
# these would not mean the same thing.
HOLYC_RESERVED = set("""include define union catch class try if else for while extern _extern return sizeof _intern do asm
goto exe break switch start end case default public offset import _import ifdef ifndef ifaot ifjit endif assert reg noreg
lastclass no_warn help_index help_file static lock defined interrupt haserrcode argpop noargpop ans ansf eps exp_1 goes inf
log10_2 log2_10 log2_e loge_2 pi rom_path sqrt2 U0 I0 U8 I8 U16 I16 U32 I32 U64 I64 F64 Bool TRUE FALSE NULL ON OFF""".split())


class Refused(Exception):
    pass


# ---------------------------------------------------------------------------------------------------------------- tokens

class Tok:
    def __init__(self, kind, text, line, file):
        self.kind, self.text, self.line, self.file = kind, text, line, file

    def __repr__(self):
        return f"{self.kind}:{self.text}"


PUNCT = ["...", "<<=", ">>=", "->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "+=", "-=", "*=", "/=",
         "%=", "&=", "|=", "^="] + list("{}[]();,:?.+-*/%&|^!~<>=")
NUM = re.compile(r"(\d+\.\d*(?:[eE][+-]?\d+)?|0[xX][0-9a-fA-F]+|\d+)([uUlL]*)")
IDENT = re.compile(r"[A-Za-z_]\w*")


def tokenize(src, file):
    toks, i, line, n = [], 0, 1, len(src)
    at_line_start = True
    while i < n:
        c = src[i]
        if c == "\n":
            line += 1
            i += 1
            at_line_start = True
            continue
        if c in " \t\r":
            i += 1
            continue
        if src.startswith("/*", i):
            j = src.index("*/", i) + 2
            toks.append(Tok("comment", src[i:j], line, file))
            line += src.count("\n", i, j)
            i = j
            continue
        if src.startswith("//", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            toks.append(Tok("comment", src[i:j], line, file))
            i = j
            continue
        if c == "#" and at_line_start:
            j = i
            while True:
                k = src.find("\n", j)
                k = n if k < 0 else k
                if src[k - 1] == "\\":
                    j = k + 1
                    continue
                break
            text = src[i:k]
            toks.append(Tok("pp", text, line, file))
            line += text.count("\n")
            i = k
            continue
        at_line_start = False
        m = NUM.match(src, i)
        if m and (c.isdigit()):
            toks.append(Tok("num", m.group(0), line, file))
            i = m.end()
            continue
        m = IDENT.match(src, i)
        if m:
            toks.append(Tok("id", m.group(0), line, file))
            i = m.end()
            continue
        if c in "'\"":
            j = i + 1
            while src[j] != c:
                j += 2 if src[j] == "\\" else 1
            toks.append(Tok("str" if c == '"' else "chr", src[i:j + 1], line, file))
            i = j + 1
            continue
        for p in PUNCT:
            if src.startswith(p, i):
                toks.append(Tok("p", p, line, file))
                i += len(p)
                break
        else:
            raise Refused(f"{file}:{line}: unexpected character {c!r}")
    toks.append(Tok("eof", "", line, file))
    return toks


# ---------------------------------------------------------------------------------------------------------------- types

class T:
    """A C type. kind: int (signed, bits), double, float, void, ptr (to), struct (name), union (name), array (to, size),
    fn (ret, params: list of (type, name)), named fn pointer typedefs keep the name in tdname."""

    def __init__(self, kind, **kw):
        self.kind = kind
        self.signed = kw.get("signed", False)
        self.bits = kw.get("bits", 0)
        self.to = kw.get("to")
        self.name = kw.get("name")
        self.size = kw.get("size")
        self.ret = kw.get("ret")
        self.params = kw.get("params")
        self.tdname = kw.get("tdname")

    def is_int(self):
        return self.kind == "int"

    def is_float(self):
        return self.kind in ("double", "float")

    def __eq__(self, o):
        return isinstance(o, T) and self.key() == o.key()

    def key(self):
        if self.kind == "int":
            return ("int", self.signed, self.bits)
        if self.kind in ("ptr", "array"):
            return (self.kind, self.to.key())
        if self.kind in ("struct", "union"):
            return (self.kind, self.name)
        if self.kind == "fn":
            return ("fn", self.ret.key(), tuple(p[0].key() for p in self.params))
        return (self.kind,)

    def __repr__(self):
        return str(self.key())


def INT(signed, bits):
    return T("int", signed=signed, bits=bits)


U64, S64, U32, S32, U16, S16, U8, S8 = INT(0, 64), INT(1, 64), INT(0, 32), INT(1, 32), INT(0, 16), INT(1, 16), INT(0, 8), INT(1, 8)
DOUBLE, FLOAT, VOID = T("double"), T("float"), T("void")

BUILTIN = {"uint64_t": U64, "int64_t": S64, "uint32_t": U32, "int32_t": S32, "uint16_t": U16, "int16_t": S16,
           "uint8_t": U8, "int8_t": S8, "size_t": U64, "uintptr_t": U64, "double": DOUBLE, "float": FLOAT, "void": VOID}


def holyc_type(t):
    """The HolyC spelling of a C type, for a declaration's base (pointers handled by the caller)."""
    if t.kind == "int":
        if getattr(t, "plain", False):
            return "I64"  # C's int: HolyC computes in 64 bits, and every value the C keeps in an int fits
        return ("I" if t.signed else "U") + str(t.bits)
    if t.kind == "double":
        return "F64"
    if t.kind == "float":
        return "U32"  # its bits: HolyC has no 32-bit float
    if t.kind == "void":
        return "U0"
    if t.kind in ("struct", "union"):
        return t.name
    raise Refused(f"no HolyC type for {t}")


def promote(t):
    if t.kind == "int" and t.bits < 32:
        return S32
    return t


def common(a, b):
    a, b = promote(a), promote(b)
    if a.kind != "int" or b.kind != "int":
        raise Refused(f"arithmetic between {a} and {b}")
    if a.signed == b.signed:
        return a if a.bits >= b.bits else b
    u, s = (a, b) if not a.signed else (b, a)
    if u.bits >= s.bits:
        return u
    return s


# HolyC's raw type ranks (Kernel/KernelA.HH): an operation's class is its higher-ranked operand's, and it is unsigned when
# either operand is.
RANK = {("I", 8): 4, ("U", 8): 5, ("I", 16): 6, ("U", 16): 7, ("I", 32): 8, ("U", 32): 9, ("I", 64): 10, ("U", 64): 11}


# ---------------------------------------------------------------------------------------------------------------- AST

class E:
    """An expression: op is num, flt, id, call, index, member, unary, cast, bin, assign. ct is its C type; hc its HolyC class,
    ('U' or 'I' or 'F' or 'P', bits)."""

    def __init__(self, op, *args, tok=None):
        self.op, self.args, self.tok = op, list(args), tok
        self.ct = None
        self.hc = None


class Parser:
    def __init__(self, toks):
        self.toks = [t for t in toks]
        self.i = 0
        self.typedefs = dict(BUILTIN)
        self.structs = {}   # name -> list of (type, name)
        self.unions = {}
        self.defines = {}   # name -> (text, type)
        self.enum_consts = {}
        self.funcs = {}     # name -> T fn
        self.globals = {}
        self.items = []     # top-level output items, in order
        self.pending = []   # comments waiting for the next item or statement

    # -- token helpers; comments are gathered as they are passed over
    def peek(self, k=0):
        j, seen = self.i, 0
        while True:
            t = self.toks[j]
            if t.kind == "comment":
                j += 1
                continue
            if seen == k:
                return t
            seen += 1
            j += 1

    def next(self):
        while self.toks[self.i].kind == "comment":
            self.pending.append(self.toks[self.i].text)
            self.i += 1
        t = self.toks[self.i]
        self.i += 1
        return t

    def take_comments(self):
        while self.toks[self.i].kind == "comment":
            self.pending.append(self.toks[self.i].text)
            self.i += 1
        c, self.pending = self.pending, []
        return c

    def at(self, text):
        return self.peek().text == text and self.peek().kind in ("p", "id")

    def expect(self, text):
        t = self.next()
        if t.text != text:
            self.fail(t, f"expected {text!r}, found {t.text!r}")
        return t

    def fail(self, t, msg):
        raise Refused(f"{t.file}:{t.line}: {msg}")

    # -- types
    def is_type_start(self):
        t = self.peek()
        return t.kind == "id" and (t.text in self.typedefs or t.text in ("const", "static", "extern", "struct", "union",
                                                                          "unsigned", "signed", "int", "long", "char",
                                                                          "short", "enum", "inline", "volatile"))

    def specifiers(self):
        storage = set()
        base = None
        words = []
        while True:
            t = self.peek()
            if t.kind != "id":
                break
            if t.text in ("const", "volatile", "inline"):
                self.next()
            elif t.text in ("static", "extern"):
                storage.add(self.next().text)
            elif t.text in ("struct", "union"):
                self.next()
                name = self.next().text
                if self.at("{"):
                    self.record_body(t.text, name)
                base = T(t.text, name=name)
            elif t.text in ("unsigned", "signed", "int", "long", "char", "short"):
                words.append(self.next().text)
            elif t.text in self.typedefs and base is None and not words:
                base = self.typedefs[self.next().text]
            else:
                break
        if words:
            if base is not None:
                self.fail(self.peek(), "mixed type words")
            signed = "unsigned" not in words
            if "char" in words:
                bits = 8
            elif "short" in words:
                bits = 16
            elif words.count("long") == 2 or (words.count("long") == 1):
                bits = 64
            else:
                bits = 32
            base = INT(signed, bits)
            base.plain = bits == 32 and signed
        if base is None:
            self.fail(self.peek(), f"expected a type, found {self.peek().text!r}")
        return storage, base

    def declarator(self, base):
        """Returns (type, name). Handles pointers, arrays, functions and (*name)(params)."""
        t = base
        while self.at("*"):
            self.next()
            while self.at("const"):
                self.next()
            t = T("ptr", to=t)
        if self.at("("):
            self.next()
            self.expect("*")
            name = self.next().text
            self.expect(")")
            params = self.params()
            return T("ptr", to=T("fn", ret=t, params=params)), name
        name = None
        if self.peek().kind == "id":
            name = self.next().text
        while True:
            if self.at("["):
                self.next()
                size = self.expr()
                self.expect("]")
                t = T("array", to=t, size=size)
            elif self.at("("):
                params = self.params()
                t = T("fn", ret=t, params=params)
            else:
                break
        return t, name

    def params(self):
        self.expect("(")
        ps = []
        if self.at("void") and self.peek(1).text == ")":
            self.next()
        while not self.at(")"):
            _, base = self.specifiers()
            pt, pn = self.declarator(base)
            if pt.kind == "array":
                pt = T("ptr", to=pt.to)
            ps.append((pt, pn))
            if self.at(","):
                self.next()
        self.expect(")")
        return ps

    def record_body(self, kind, name):
        self.expect("{")
        fields = []
        while not self.at("}"):
            _, base = self.specifiers()
            while True:
                ft, fn = self.declarator(base)
                fields.append((ft, fn))
                if self.at(","):
                    self.next()
                    continue
                break
            semi = self.expect(";")
            t = self.toks[self.i]
            if t.kind == "comment" and t.line == semi.line:
                self.i += 1
                fields[-1] = fields[-1] + (t.text,)
        self.expect("}")
        (self.structs if kind == "struct" else self.unions)[name] = fields
        self.items.append(("record", kind, name, fields, self.take_comments()))

    # -- top level
    def unit(self):
        guards = []
        while self.peek().kind != "eof":
            t = self.peek()
            if t.kind == "pp":
                comments = self.take_comments()
                self.next()
                self.preprocessor(t, guards, comments)
                continue
            comments = self.take_comments()
            if self.at("enum"):
                self.next()
                self.enum(comments)
                continue
            if self.at("typedef"):
                self.next()
                self.typedef(comments)
                continue
            storage, base = self.specifiers()
            if self.at(";"):
                self.next()
                self.items[-1] = self.items[-1][:4] + (comments + self.items[-1][4],)
                continue
            dt, name = self.declarator(base)
            if dt.kind == "fn":
                self.funcs[name] = dt
                if self.at(";"):
                    self.next()
                    if name not in EXTERNS:
                        self.items.append(("proto", name, dt, comments))
                    continue
                body = self.block(top=True)
                self.items.append(("func", name, dt, body, comments))
                continue
            self.globals[name] = dt
            init = None
            if self.at("="):
                self.next()
                init = self.expr()
            self.expect(";")
            self.items.append(("global", name, dt, init, comments))
        if guards:
            raise Refused(f"unclosed #if: {guards}")

    def preprocessor(self, t, guards, comments):
        words = t.text[1:].split(None, 2)
        d = words[0]
        if comments:
            self.items.append(("comments", comments))
        if d == "include":
            return
        if d == "ifndef":
            guards.append(words[1])
            return
        if d == "endif":
            guards.pop()
            return
        if d == "define":
            name = words[1]
            if guards and name == guards[-1]:
                return
            if "(" in name:
                self.fail(t, "function-like macro")
            body = words[2].split("/*")[0].strip() if len(words) > 2 else ""
            sub = Parser(tokenize(body, t.file))
            e = sub.expr_with(self)
            self.defines[name] = e
            self.items.append(("define", name, e, []))
            return
        self.fail(t, f"#{d} is outside the subset")

    def enum(self, comments):
        self.expect("{")
        value = 0
        first = True
        while not self.at("}"):
            name = self.next().text
            if self.at("="):
                self.next()
                e = self.expr()
                value = const_value(e, self)
            self.enum_consts[name] = value
            self.items.append(("define", name, num_expr(value), comments if first else self.take_comments()))
            first = False
            value += 1
            if self.at(","):
                self.next()
        self.expect("}")
        self.expect(";")

    def typedef(self, comments):
        storage, base = self.specifiers()
        dt, name = self.declarator(base)
        self.expect(";")
        if dt.kind == "ptr" and dt.to.kind == "fn":
            dt = T("ptr", to=dt.to, tdname=name)
        self.typedefs[name] = dt
        if dt.kind in ("struct", "union") and dt.name == name:
            # typedef struct name {...} name: the record was emitted when its body was read
            if comments and self.items and self.items[-1][0] == "record":
                r = self.items[-1]
                self.items[-1] = r[:4] + (comments + r[4],)
            return
        if dt.kind == "ptr" and dt.to.kind == "fn":
            if comments:
                self.items.append(("comments", comments))
            return
        self.fail(self.peek(), f"typedef {name} is outside the subset")

    # -- statements
    def block(self, top=False):
        self.expect("{")
        stmts = []
        while not self.at("}"):
            stmts.append(self.statement())
        self.expect("}")
        if top:
            return ("block", stmts)
        trailing = self.take_comments()
        if trailing:
            stmts.append(("comments", trailing))
        return ("block", stmts)

    def statement(self):
        comments = self.take_comments()
        s = self.statement1()
        if comments:
            return ("seq", [("comments", comments), s])
        return s

    def statement1(self):
        t = self.peek()
        if self.at("{"):
            return self.block()
        if self.at("if"):
            self.next()
            self.expect("(")
            c = self.expr()
            self.expect(")")
            a = self.statement()
            b = None
            if self.at("else"):
                self.next()
                b = self.statement()
            return ("if", c, a, b)
        if self.at("while"):
            self.next()
            self.expect("(")
            c = self.expr()
            self.expect(")")
            return ("while", c, self.statement())
        if self.at("switch"):
            self.next()
            self.expect("(")
            c = self.expr()
            self.expect(")")
            return ("switch", c, self.block())
        if self.at("case"):
            self.next()
            e = self.expr()
            self.expect(":")
            return ("case", e)
        if self.at("default"):
            self.next()
            self.expect(":")
            return ("default",)
        if self.at("break"):
            self.next()
            self.expect(";")
            return ("break",)
        if self.at("return"):
            self.next()
            e = None if self.at(";") else self.expr()
            self.expect(";")
            return ("return", e, t)
        if self.at(";"):
            self.next()
            return ("empty",)
        for kw in ("for", "do", "continue", "goto"):
            if self.at(kw):
                self.fail(t, f"{kw} is outside the subset")
        if self.is_type_start():
            _, base = self.specifiers()
            decls = []
            while True:
                dt, name = self.declarator(base)
                init = None
                if self.at("="):
                    self.next()
                    init = self.expr()
                decls.append((dt, name, init, t))
                if self.at(","):
                    self.next()
                    continue
                break
            self.expect(";")
            return ("decl", decls)
        e = self.expr()
        self.expect(";")
        return ("expr", e)

    # -- expressions, by C's precedence
    BIN = [["||"], ["&&"], ["|"], ["^"], ["&"], ["==", "!="], ["<", ">", "<=", ">="], ["<<", ">>"], ["+", "-"],
           ["*", "/", "%"]]

    def expr_with(self, outer):
        self.typedefs = outer.typedefs
        return self.expr()

    def expr(self):
        lhs = self.binary(0)
        if self.peek().kind == "p" and self.peek().text in ("=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=",
                                                             ">>="):
            t = self.next()
            if t.text != "=":
                self.fail(t, "compound assignment is outside the subset")
            rhs = self.expr()
            return E("assign", lhs, rhs, tok=t)
        if self.at("?"):
            self.fail(self.peek(), "?: is outside the subset")
        return lhs

    def binary(self, level):
        if level == len(self.BIN):
            return self.unary()
        lhs = self.binary(level + 1)
        while self.peek().kind == "p" and self.peek().text in self.BIN[level]:
            t = self.next()
            rhs = self.binary(level + 1)
            lhs = E("bin", t.text, lhs, rhs, tok=t)
        return lhs

    def unary(self):
        t = self.peek()
        if t.kind == "p" and t.text in ("!", "~", "-", "&", "*", "+"):
            self.next()
            return E("unary", t.text, self.unary(), tok=t)
        if t.kind == "p" and t.text in ("++", "--"):
            self.fail(t, f"{t.text} is outside the subset")
        if t.text == "sizeof":
            self.fail(t, "sizeof is outside the subset")
        if self.at("(") and self.peek(1).kind == "id" and (self.peek(1).text in self.typedefs or
                                                         self.peek(1).text in ("const", "unsigned", "signed", "int",
                                                                               "long", "char", "short", "struct",
                                                                               "union")):
            self.next()
            _, base = self.specifiers()
            ct, _ = self.declarator(base)
            self.expect(")")
            return E("cast", ct, self.unary(), tok=t)
        return self.postfix(self.primary())

    def postfix(self, e):
        while True:
            t = self.peek()
            if self.at("("):
                self.next()
                args = []
                while not self.at(")"):
                    args.append(self.expr())
                    if self.at(","):
                        self.next()
                self.expect(")")
                e = E("call", e, args, tok=t)
            elif self.at("["):
                self.next()
                i = self.expr()
                self.expect("]")
                e = E("index", e, i, tok=t)
            elif self.at(".") or self.at("->"):
                self.next()
                e = E("member", e, self.next().text, t.text == "->", tok=t)
            elif t.kind == "p" and t.text in ("++", "--"):
                self.fail(t, f"{t.text} is outside the subset")
            else:
                return e

    def primary(self):
        t = self.next()
        if t.kind == "num":
            m = NUM.fullmatch(t.text)
            body, suffix = m.group(1), m.group(2).lower()
            if "." in body or "e" in body.lower() and not body.lower().startswith("0x"):
                e = E("flt", body, tok=t)
                e.ct = DOUBLE
                return e
            return num_expr(int(body, 0), suffix, t)
        if t.kind == "id":
            return E("id", t.text, tok=t)
        if t.kind == "p" and t.text == "(":
            e = self.expr()
            self.expect(")")
            return e
        self.fail(t, f"unexpected {t.text!r}")


def num_expr(v, suffix="", tok=None):
    e = E("num", v, tok=tok)
    unsigned = "u" in suffix
    longs = suffix.count("l")
    if longs:
        e.ct = U64 if unsigned else (S64 if v < 2 ** 63 else U64)
    elif unsigned:
        e.ct = U32 if v < 2 ** 32 else U64
    else:
        e.ct = S32 if v < 2 ** 31 else (U32 if v < 2 ** 32 and tok is not None and tok.text.lower().startswith("0x")
                                         else (S64 if v < 2 ** 63 else U64))
    return e


def const_value(e, p):
    if e.op == "num":
        return e.args[0]
    if e.op == "id" and e.args[0] in p.enum_consts:
        return p.enum_consts[e.args[0]]
    raise Refused("enum value is not a constant")


# ---------------------------------------------------------------------------------------------------------------- emitter

class Emitter:
    def __init__(self, p):
        self.p = p
        self.out = []
        self.renamed = {}
        self.defined_funcs = set()

    def name(self, n):
        return n + "_" if n in HOLYC_RESERVED else n

    # -- declarations
    def decl(self, t, name):
        """A HolyC declaration of name with C type t."""
        stars = ""
        while t.kind == "ptr" and t.to.kind != "fn":
            stars += "*"
            t = t.to
        if t.kind == "ptr" and t.to.kind == "fn":
            f = t.to
            # The parameters are named apart from the locals: in HolyC they could collide with them.
            params = ", ".join(self.decl(pt, "_" + (pn or f"a{k}")) for k, (pt, pn) in enumerate(f.params))
            return f"{self.decl(f.ret, '').strip()} {stars}(*{self.name(name)})({params})"
        if t.kind == "array":
            return f"{self.decl(t.to, '')} {stars}{self.name(name)}[{self.expr(t.size)}]"
        base = "U8" if t.kind == "void" and stars else holyc_type(t)
        return f"{base} {stars}{self.name(name)}" if name else f"{base}{(' ' + stars) if stars else ''}"

    # -- comments
    def comments(self, cs, indent):
        for c in cs:
            c = c.replace("$", "$$")
            lines = c.split("\n")
            for k, l in enumerate(lines):
                l = l.rstrip()
                self.out.append((indent if k == 0 or not l.startswith(" ") else "") + l if k == 0 else l)

    # -- types of expressions
    def scope_type(self, name, tok):
        if name in self.locals:
            return self.locals[name]
        if name in self.p.globals:
            return self.p.globals[name]
        if name in self.p.enum_consts:
            return S32
        if name in self.p.defines:
            return self.typed(self.p.defines[name]).ct
        if name in self.p.funcs:
            return self.p.funcs[name]
        raise Refused(f"{tok.file}:{tok.line}: {name} is not declared")

    def typed(self, e):
        """Fills in e.ct (C type) and e.hc (HolyC class) bottom up, and checks the subset."""
        if e.ct is not None and e.op in ("num", "flt"):
            e.hc = ("F", 64) if e.op == "flt" else ("I", 64)
            return e
        op = e.op
        if op == "id":
            n = e.args[0]
            e.ct = self.scope_type(n, e.tok)
            if n not in self.locals:
                if n in self.p.enum_consts:
                    e.cval = self.p.enum_consts[n]
                elif n in self.p.defines and self.p.defines[n].op == "num":
                    e.cval = self.p.defines[n].args[0]
        elif op == "call":
            f = e.args[0]
            if f.op != "id":
                raise Refused(f"{e.tok.file}:{e.tok.line}: call through an expression")
            ft = self.scope_type(f.args[0], f.tok)
            if ft.kind == "ptr":
                ft = ft.to
            for a in e.args[1]:
                self.typed(a)
            if len(e.args[1]) != len(ft.params):
                raise Refused(f"{e.tok.file}:{e.tok.line}: wrong number of arguments")
            e.ct = ft.ret
        elif op == "index":
            a = self.typed(e.args[0])
            self.typed(e.args[1])
            if a.ct.kind not in ("ptr", "array"):
                raise Refused(f"{e.tok.file}:{e.tok.line}: index of a non-pointer")
            e.ct = a.ct.to
        elif op == "member":
            a = self.typed(e.args[0])
            rt = a.ct.to if e.args[2] else a.ct
            fields = (self.p.structs if rt.kind == "struct" else self.p.unions).get(rt.name)
            if fields is None:
                raise Refused(f"{e.tok.file}:{e.tok.line}: member of {rt}")
            for ft, fn, *_ in fields:
                if fn == e.args[1]:
                    e.ct = ft
                    break
            else:
                raise Refused(f"{e.tok.file}:{e.tok.line}: no member {e.args[1]}")
        elif op == "unary":
            a = self.typed(e.args[1])
            o = e.args[0]
            if o == "!":
                e.ct = S32
            elif o in ("-", "~", "+"):
                if a.ct.is_float():
                    raise Refused(f"{e.tok.file}:{e.tok.line}: {o} on a float")
                e.ct = promote(a.ct)
            elif o == "&":
                e.ct = T("ptr", to=a.ct)
            else:
                e.ct = a.ct.to
        elif op == "cast":
            self.typed(e.args[1])
            e.ct = e.args[0]
        elif op == "bin":
            o, a, b = e.args[0], self.typed(e.args[1]), self.typed(e.args[2])
            if a.ct.is_float() or b.ct.is_float():
                if o not in "+-*/" or a.ct != DOUBLE or b.ct != DOUBLE:
                    raise Refused(f"{e.tok.file}:{e.tok.line}: {o} on {a.ct} and {b.ct} is outside the subset")
                e.ct = DOUBLE
            elif o in ("&&", "||", "==", "!=", "<", ">", "<=", ">="):
                if a.ct.kind == "ptr" or b.ct.kind == "ptr":
                    raise Refused(f"{e.tok.file}:{e.tok.line}: pointer comparison")
                e.ct = S32
            elif o in ("<<", ">>"):
                e.ct = promote(a.ct)
            elif a.ct.kind in ("ptr", "array") and o in "+-":
                e.ct = T("ptr", to=a.ct.to)
            else:
                e.ct = common(a.ct, b.ct)
        elif op == "assign":
            self.typed(e.args[0])
            self.typed(e.args[1])
            e.ct = e.args[0].ct
        e.hc = hc_class(e)
        return e

    # -- expressions
    def expr(self, e, ctx=None):
        """HolyC text for a typed expression. ctx names what consumes it, for the narrow-arithmetic check."""
        if e.ct is None:
            self.typed(e)
        return self.ex(e, top=True)

    def wrap(self, e, s):
        """Parenthesised if e is itself an operator expression, so its grouping cannot change."""
        return f"({s})" if e.op in ("bin", "assign", "unary", "cast") or s.startswith("-") else s

    def operand(self, e, cast=None):
        s = self.ex(e)
        if cast:
            return f"{self.wrap(e, s) if e.op != 'cast' else '(' + s + ')'}({cast})"
        return self.wrap(e, s)

    def narrow_check(self, e, why):
        """Refuses 32-bit unsigned arithmetic whose wrapped value matters before a truncating store."""
        if e.op == "bin" and e.args[0] in ("+", "-", "*", "<<") and e.ct.kind == "int" and e.ct.bits == 32 \
                and not e.ct.signed:
            raise Refused(f"{e.tok.file}:{e.tok.line}: 32-bit unsigned {e.args[0]} reaches {why}: in C it wraps, "
                          f"in HolyC it does not")
        if e.op == "unary" and e.args[0] in ("-", "~") and e.ct.kind == "int" and e.ct.bits == 32 and not e.ct.signed:
            raise Refused(f"{e.tok.file}:{e.tok.line}: 32-bit unsigned {e.args[0]} reaches {why}")

    def ex(self, e, top=False):
        op = e.op
        if op == "num":
            v = e.args[0]
            was_hex = e.tok is not None and e.tok.text.lower().startswith("0x")
            return hex(v).upper().replace("0X", "0x") if v >= 2 ** 31 or was_hex else str(v)
        if op == "flt":
            return e.args[0]
        if op == "id":
            n = e.args[0]
            return self.name(n)
        if op == "call":
            f = e.args[0].args[0]
            ft = self.scope_type(f, e.tok)
            args = []
            fn = ft.to if ft.kind == "ptr" else ft
            for (pt, _), a in zip(fn.params, e.args[1]):
                args.append(self.convert(a, pt, "an argument"))
            callee = EXTERNS.get(f, self.name(f))
            if ft.kind == "ptr":
                callee = f"(*{callee})"
            elif f not in EXTERNS and f not in self.defined_funcs:
                self.need_proto.add(f)
            return f"{callee}({', '.join(args)})"
        if op == "index":
            self.narrow_check(e.args[1], "an index")
            return f"{self.operand(e.args[0])}[{self.ex(e.args[1], top=True)}]"
        if op == "member":
            return f"{self.operand(e.args[0])}{'->' if e.args[2] else '.'}{e.args[1]}"
        if op == "unary":
            o, a = e.args
            if o == "+":
                return self.ex(a, top)
            return f"{o}{self.operand(a)}"
        if op == "cast":
            return self.cast(e.args[1], e.args[0])
        if op == "bin":
            return self.binop(e)
        if op == "assign":
            lhs, rhs = e.args
            return f"{self.ex(lhs)} = {self.convert(rhs, lhs.ct, 'a store')}"
        raise Refused(f"cannot emit {op}")

    def convert(self, e, to, why):
        """e, as C converts it implicitly to type to: in an assignment, an argument or a return."""
        if to.is_float() or e.ct.is_float():
            if to != e.ct:
                raise Refused(f"{e.tok.file}:{e.tok.line}: implicit conversion from {e.ct} to {to}")
            return self.ex(e, top=True)
        if to.kind == "int" and e.ct.kind == "int":
            if to.bits < 64 and (e.ct.bits > to.bits):
                return self.cast(e, to)
            if to.bits > 32 and e.ct.bits <= 32:
                self.narrow_check(e, why + " of a wider type")
        return self.ex(e, top=True)

    def cast(self, a, to):
        f = a.ct
        if to.kind == "void":
            raise Refused(f"{a.tok.file}:{a.tok.line}: a cast to void is only a statement")
        if to == DOUBLE:
            if f == DOUBLE:
                return self.ex(a)
            if f == FLOAT:
                return f"NfF32ToF64({self.ex(a, top=True)})"
            if f.kind == "int" and (f.signed or f.bits < 64):
                self.narrow_check(a, "a conversion to double")
                return f"NfI64ToF64({self.ex(a, top=True)})"
            raise Refused(f"{a.tok.file}:{a.tok.line}: conversion from {f} to double")
        if to == FLOAT:
            if f == DOUBLE:
                return f"NfF64ToF32({self.ex(a, top=True)})"
            raise Refused(f"{a.tok.file}:{a.tok.line}: conversion from {f} to float")
        if f.is_float():
            raise Refused(f"{a.tok.file}:{a.tok.line}: conversion from {f} to {to}")
        if to.kind == "ptr":
            if f.kind != "ptr":
                raise Refused(f"{a.tok.file}:{a.tok.line}: integer to pointer")
            return self.ex(a)
        if to.kind != "int":
            raise Refused(f"{a.tok.file}:{a.tok.line}: cast to {to}")
        if f.kind == "ptr":
            raise Refused(f"{a.tok.file}:{a.tok.line}: pointer to integer")
        if to.bits == 64:
            if f.bits < 64:
                self.narrow_check(a, "a 64-bit cast")
            return self.operand(a, "I64" if to.signed else "U64")
        if not to.signed:
            if not f.signed and f.bits <= to.bits:
                return self.ex(a)
            return f"({self.operand(a)} & {hex((1 << to.bits) - 1).upper().replace('0X', '0x')})"
        if to.bits == 32:
            if f.signed and f.bits <= 32:
                return self.ex(a)
            return f"NfSx32({self.ex(a, top=True)})"
        raise Refused(f"{a.tok.file}:{a.tok.line}: cast to {to}")

    def binop(self, e):
        o, a, b = e.args
        if e.ct == DOUBLE:
            fn = {"+": "NfFAdd", "-": "NfFSub", "*": "NfFMul", "/": "NfFDiv"}[o]
            return f"{fn}({self.ex(a, top=True)}, {self.ex(b, top=True)})"
        if o in ("&&", "||"):
            return f"{self.operand(a)} {o} {self.operand(b)}"
        ca, cb = None, None
        if o in ("<", ">", "<=", ">=", "/", "%", "==", "!="):
            ct = common(a.ct, b.ct)
            if o not in ("==", "!="):
                self.narrow_check(a, f"a {o}")
                self.narrow_check(b, f"a {o}")
                ca, cb = self.sign_casts(a, b, ct.signed)
            elif ct.bits == 32 and not ct.signed and any(x.ct.signed and not nonneg(x) for x in (a, b)):
                raise Refused(f"{e.tok.file}:{e.tok.line}: 32-bit == between signed and unsigned")
        elif o == ">>":
            self.narrow_check(a, "a shift right")
            lt = promote(a.ct)
            if lt.signed:
                ca = "I64" if hc_unsigned(a) else None
                cb = "I64" if hc_unsigned(b) else None
            else:
                ca = "U64" if not hc_unsigned(a) else None
        return f"{self.operand(a, ca)} {o} {self.operand(b, cb)}"

    def sign_casts(self, a, b, signed):
        if signed:
            return ("I64" if hc_unsigned(a) and not nonneg(b) else None,
                    "I64" if hc_unsigned(b) and not nonneg(a) else None)
        if hc_unsigned(a) or hc_unsigned(b):
            return None, None
        return "U64", None

    # -- statements
    def collect_locals(self, s, out):
        if s is None:
            return
        k = s[0]
        if k == "decl":
            for dt, name, init, t in s[1]:
                if name in out and out[name] != dt:
                    raise Refused(f"{t.file}:{t.line}: {name} declared twice with different types; HolyC has no "
                                  f"block scope")
                out[name] = dt
        elif k in ("block", "seq"):
            for x in s[1]:
                self.collect_locals(x, out)
        elif k == "if":
            self.collect_locals(s[2], out)
            self.collect_locals(s[3], out)
        elif k in ("while", "switch"):
            self.collect_locals(s[2], out)

    def stmt(self, s, ind):
        k = s[0]
        o = self.out
        if k == "comments":
            self.comments(s[1], ind)
        elif k == "seq":
            for x in s[1]:
                self.stmt(x, ind)
        elif k == "block":
            for x in s[1]:
                self.stmt(x, ind)
        elif k == "decl":
            for dt, name, init, t in s[1]:
                if init is not None:
                    self.typed(init)
                    o.append(f"{ind}{self.name(name)} = {self.convert(init, dt, 'an initialiser')};")
        elif k == "expr":
            e = s[1]
            if e.op == "cast" and e.args[0].kind == "void":
                return
            if e.op not in ("assign", "call"):
                raise Refused(f"{e.tok.file}:{e.tok.line}: an expression statement must be an assignment or a call")
            o.append(f"{ind}{self.expr(e)};")
        elif k == "if":
            o.append(f"{ind}if ({self.expr(s[1])}) {{")
            self.stmt(s[2], ind + "  ")
            b = s[3]
            while b is not None and b[0] == "if":
                o.append(f"{ind}}} else if ({self.expr(b[1])}) {{")
                self.stmt(b[2], ind + "  ")
                b = b[3]
            if b is not None:
                o.append(f"{ind}}} else {{")
                self.stmt(b, ind + "  ")
            o.append(f"{ind}}}")
        elif k == "while":
            o.append(f"{ind}while ({self.expr(s[1])}) {{")
            self.stmt(s[2], ind + "  ")
            o.append(f"{ind}}}")
        elif k == "switch":
            o.append(f"{ind}switch ({self.expr(s[1])}) {{")
            for x in s[2][1]:
                if x[0] in ("case", "default") or (x[0] == "seq" and x[1][-1][0] in ("case", "default")):
                    self.stmt(x, ind + "  ")
                else:
                    self.stmt(x, ind + "    ")
            o.append(f"{ind}}}")
        elif k == "case":
            o.append(f"{ind}case {self.expr(s[1])}:")
        elif k == "default":
            o.append(f"{ind}default:")
        elif k == "break":
            o.append(f"{ind}break;")
        elif k == "return":
            if s[1] is None:
                o.append(f"{ind}return;")
            else:
                self.typed(s[1])
                o.append(f"{ind}return {self.convert(s[1], self.ret, 'a return')};")
        elif k == "empty":
            pass
        else:
            raise Refused(f"cannot emit {k}")

    # -- the file
    def run(self):
        self.need_proto = set()
        o = self.out
        for item in self.p.items:
            k = item[0]
            if k == "comments":
                self.comments(item[1], "")
            elif k == "define":
                _, name, e, cs = item
                self.comments(cs, "")
                self.locals = {}
                o.append(f"#define {name} {self.expr(e)}")
            elif k == "record":
                _, kind, name, fields, cs = item
                self.comments(cs, "")
                o.append(f"{'class' if kind == 'struct' else 'union'} {name}")
                o.append("{")
                for f in fields:
                    self.locals = {}
                    tail = (" " + f[2].replace("$", "$$")) if len(f) > 2 else ""
                    o.append(f"  {self.decl(f[0], f[1])};{tail}")
                o.append("};")
                o.append("")
            elif k == "proto":
                _, name, dt, cs = item
                self.protos = getattr(self, "protos", {})
                self.protos[name] = (dt, cs)
            elif k == "global":
                _, name, dt, init, cs = item
                self.comments(cs, "")
                self.locals = {}
                o.append(f"{self.decl(dt, name)}{(' = ' + self.expr(init)) if init is not None else ''};")
            elif k == "func":
                _, name, dt, body, cs = item
                self.comments(cs, "")
                self.locals = {pn: pt for pt, pn in dt.params}
                local_types = {}
                self.collect_locals(body, local_types)
                for n in local_types:
                    if n in self.locals:
                        raise Refused(f"{name}: local {n} shadows a parameter")
                self.locals.update(local_types)
                self.ret = dt.ret
                params = ", ".join(self.decl(pt, pn) for pt, pn in dt.params)
                o.append(f"{self.decl(dt.ret, '').strip()} {self.name(name)}({params})")
                o.append("{")
                for n, t in local_types.items():
                    o.append(f"  {self.decl(t, n)};")
                self.stmt(body, "  ")
                o.append("}")
                o.append("")
                self.defined_funcs.add(name)
        if self.need_proto:
            raise Refused(f"called before they are defined: {sorted(self.need_proto)}")
        while o and o[-1] == "":
            o.pop()
        return "\n".join(o) + "\n"


def hc_class(e):
    t = e.ct
    if t is None:
        return None
    if t.kind == "int":
        if e.op in ("num",):
            return ("I", 64)
        if e.op == "bin" and e.args[0] not in ("<<", ">>"):
            a, b = e.args[1].hc, e.args[2].hc
            if a and b and a[0] in "IU" and b[0] in "IU":
                return max(a, b, key=lambda c: RANK[c])
        if e.op == "bin":
            return e.args[1].hc
        if e.op == "cast":
            return ("I" if t.signed else "U", 64) if t.bits == 64 else ("I" if t.signed else "U", t.bits)
        if e.op == "unary" and e.args[0] in ("-", "~"):
            return e.args[1].hc
        return ("I" if t.signed else "U", t.bits)
    if t.is_float():
        return ("F", 64)
    return ("P", 64)


def hc_unsigned(e):
    return e.hc is not None and e.hc[0] == "U"


def nonneg(e):
    """Known to be at least 0 and below 2^63: a narrow unsigned value, or such a constant."""
    if e.op == "num":
        return e.args[0] < 2 ** 63
    if getattr(e, "cval", None) is not None:
        return 0 <= e.cval < 2 ** 63
    return e.ct.kind == "int" and not e.ct.signed and e.ct.bits < 64


# ---------------------------------------------------------------------------------------------------------------- main

HEADER = """// Generated by templeos/c2hc.py from {sources}: do not edit.
// The C VM, in HolyC: see docs/templeos.md. NfFloat.HC must be included first.

"""


def translate():
    toks = []
    for s in SOURCES:
        with open(os.path.join(ROOT, s)) as f:
            toks.extend(tokenize(f.read(), s)[:-1])
    toks.append(Tok("eof", "", 0, ""))
    p = Parser(toks)
    p.unit()
    return HEADER.format(sources=", ".join(SOURCES)) + Emitter(p).run()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    try:
        text = translate()
    except Refused as e:
        print(f"c2hc: {e}", file=sys.stderr)
        return 1
    path = os.path.join(ROOT, OUT)
    if args.check:
        have = open(path).read() if os.path.exists(path) else ""
        if have != text:
            print(f"c2hc: {OUT} is not what the C translates to; run python3 templeos/c2hc.py", file=sys.stderr)
            return 1
        print(f"c2hc: {OUT} is in step with the C")
        return 0
    with open(path, "w") as f:
        f.write(text)
    print(f"c2hc: wrote {OUT}, {text.count(chr(10))} lines")
    return 0


if __name__ == "__main__":
    sys.exit(main())
