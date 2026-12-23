#!/usr/bin/env python3
"""Runs the WebAssembly semantics of ../wasmSemScript.sml and node's engine, which is Chrome's, on the same random programs, and compares
how each ends: its result or trap, its memory, its globals and the host calls it made. The semantics is run by EVAL, inside the logic.

Programs are valid WebAssembly by construction, end, and come in two kinds. Those of --emitted use only the instructions pan_to_wasm
emits, and the proofs rest on these. The others use every instruction the semantics has, except call_indirect and return_call_indirect.

The semantics has a memory of 64 bytes, and the engine has one of 65,536 of which it uses the last 64: every load and store's offset is
65,472 more there, so both trap at the same addresses.

Needs HOLDIR and CAKEMLDIR, wasmEvalTheory built (Holmake here), and node. The HOL process goes through HOL_RUN, if it is set.

With fewer than some 3,000 programs a kind of trap can fail to come up, which is a failure.

usage: semantics.py [--count N] [--seed N] [--emitted] [--keep DIR]
"""
import argparse
import collections
import json
import os
import random
import re
import shlex
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
WINDOW = 64
BASE = 65536 - WINDOW
I, L = "i", "l"
HT = {I: "Tnum Int W32", L: "Tnum Int W64"}
BT = {I: 0x7F, L: 0x7E}
W = {I: "W32", L: "W64"}

# name: (opcode bytes, HOL, operand types, result type, emitted by pan_to_wasm)
OPS = {}


def op(name, code, hol, args, res, emitted=False):
    OPS[name] = (code if isinstance(code, bytes) else bytes([code]), hol, args, res, emitted)


for t, eqz, cmp0, una, bin0 in ((I, 0x45, 0x46, 0x67, 0x6A), (L, 0x50, 0x51, 0x79, 0x7C)):
    w = W[t]
    op(t + ".eqz", eqz, f"Numeric (N_eqz {w})", [t], I, True)
    for k, (n, h, e) in enumerate([("eq", "Eq Int", t == L), ("ne", "Ne Int", t == L), ("lt_s", "Lt_ Signed", t == L), ("lt_u", "Lt_ Unsigned", t == L),
                                   ("gt_s", "Gt_ Signed", 0), ("gt_u", "Gt_ Unsigned", 0), ("le_s", "Le_ Signed", 0), ("le_u", "Le_ Unsigned", 0),
                                   ("ge_s", "Ge_ Signed", t == L), ("ge_u", "Ge_ Unsigned", t == L)]):
        op(f"{t}.{n}", cmp0 + k, f"Numeric (N_compare ({h} {w}))", [t, t], I, bool(e))
    for k, (n, h) in enumerate([("clz", "Clz"), ("ctz", "Ctz"), ("popcnt", "Popcnt")]):
        op(f"{t}.{n}", una + k, f"Numeric (N_unary ({h} {w}))", [t], t)
    for k, (n, h, e) in enumerate([("add", "Add Int", 1), ("sub", "Sub Int", 1), ("mul", "Mul Int", 1), ("div_s", "Div_ Signed", 0), ("div_u", "Div_ Unsigned", 0),
                                   ("rem_s", "Rem_ Signed", 0), ("rem_u", "Rem_ Unsigned", 0), ("and", "And", 1), ("or", "Or", 1), ("xor", "Xor", 1),
                                   ("shl", "Shl", 1), ("shr_s", "Shr_ Signed", 1), ("shr_u", "Shr_ Unsigned", 1), ("rotl", "Rotl", 0), ("rotr", "Rotr", 1)]):
        op(f"{t}.{n}", bin0 + k, f"Numeric (N_binary ({h} {w}))", [t, t], t, t == L and bool(e))
op("wrap", 0xA7, "Numeric (N_convert WrapI64)", [L], I, True)
op("extend_s", 0xAC, "Numeric (N_unary (ExtendI32_ Signed))", [I], L)
op("extend_u", 0xAD, "Numeric (N_unary (ExtendI32_ Unsigned))", [I], L, True)
op("i.extend8", 0xC0, "Numeric (N_unary (Extend8s W32))", [I], I)
op("i.extend16", 0xC1, "Numeric (N_unary (Extend16s W32))", [I], I)
op("l.extend8", 0xC2, "Numeric (N_unary (Extend8s W64))", [L], L)
op("l.extend16", 0xC3, "Numeric (N_unary (Extend16s W64))", [L], L)
op("l.extend32", 0xC4, "Numeric (N_unary Extend32s)", [L], L)

# name: (opcode, HOL with the offset and alignment left, value type, emitted)
LOADS = {"i.load": (0x28, "Load Int W32", I, 0), "l.load": (0x29, "Load Int W64", L, 1)}
for k, (n, h, t, e) in enumerate([("i.load8_s", "LoadNarrow I8x16 Signed W32", I, 0), ("i.load8_u", "LoadNarrow I8x16 Unsigned W32", I, 0),
                                  ("i.load16_s", "LoadNarrow I16x8 Signed W32", I, 0), ("i.load16_u", "LoadNarrow I16x8 Unsigned W32", I, 0),
                                  ("l.load8_s", "LoadNarrow I8x16 Signed W64", L, 0), ("l.load8_u", "LoadNarrow I8x16 Unsigned W64", L, 1),
                                  ("l.load16_s", "LoadNarrow I16x8 Signed W64", L, 0), ("l.load16_u", "LoadNarrow I16x8 Unsigned W64", L, 0),
                                  ("l.load32_s", "LoadNarrow32 Signed", L, 0), ("l.load32_u", "LoadNarrow32 Unsigned", L, 0)]):
    LOADS[n] = (0x2C + k, h, t, e)
STORES = {"i.store": (0x36, "Store Int W32", I, 0), "l.store": (0x37, "Store Int W64", L, 1),
          "i.store8": (0x3A, "StoreNarrow I8x16 W32", I, 0), "i.store16": (0x3B, "StoreNarrow I16x8 W32", I, 0),
          "l.store8": (0x3C, "StoreNarrow I8x16 W64", L, 1), "l.store16": (0x3D, "StoreNarrow I16x8 W64", L, 0),
          "l.store32": (0x3E, "StoreNarrow32", L, 0)}


def uleb(n):
    out = b""
    while True:
        b, n = n & 127, n >> 7
        if n == 0:
            return out + bytes([b])
        out += bytes([b | 128])


def sleb(n):
    out = b""
    while True:
        b, n = n & 127, n >> 7
        if (n == 0 and not b & 64) or (n == -1 and b & 64):
            return out + bytes([b])
        out += bytes([b | 128])


def signed(v, bits):
    return v - (1 << bits) if v >> (bits - 1) else v


class Gen:
    """One program: functions, each calling only later ones, so it ends; loops count down a local of their own."""

    def __init__(self, rng, emitted):
        self.r, self.emitted = rng, emitted
        self.ops = [n for n, o in OPS.items() if o[4] or not emitted]
        self.loads = [n for n, o in LOADS.items() if o[3] or not emitted]
        self.stores = [n for n, o in STORES.items() if o[3] or not emitted]
        self.used = collections.Counter()
        n = rng.randrange(1, 4)
        self.types = [([], rng.choice([I, L]) if not emitted else L)] + [
            ([rng.choice([I, L]) if not emitted else L for _ in range(rng.randrange(3))], rng.choice([I, L]) if not emitted else L) for _ in range(n - 1)]
        self.globals = [(I, self.val(I)), (L, self.val(L))]
        self.mem = [7 if rng.random() < 0.08 else rng.randrange(256) for _ in range(WINDOW)]
        self.funcs = [self.func(k) for k in range(n)]

    def val(self, t):
        b = 32 if t == I else 64
        r = self.r
        return r.choice([lambda: r.randrange(1 << b), lambda: r.randrange(70), lambda: r.choice([0, 1, (1 << b) - 1, 1 << (b - 1), (1 << (b - 1)) - 1]),
                         lambda: (1 << r.randrange(b)) + r.randrange(-1, 2) & (1 << b) - 1])()

    def func(self, k):
        self.k = k
        ps, res = self.types[k]
        self.locals = list(ps) + [self.r.choice([I, L]) if not self.emitted else L for _ in range(self.r.randrange(1, 4))]
        self.budget, self.counters = self.r.randrange(8, 45), set()
        body = self.seq([], res, [("func", res, None)])
        return ps, res, self.locals[len(ps):], body

    def const(self, t):
        if t == I and self.emitted:
            return [("const", L, self.val(L)), ("op", "wrap")]
        return [("const", t, self.val(t))]

    def push(self, t):
        ls = [i for i, u in enumerate(self.locals) if u == t]
        if ls and self.r.random() < 0.5:
            return [("lget", self.r.choice(ls))]
        if not self.emitted and self.r.random() < 0.15:
            return [("gget", 0 if t == I else 1)]
        return self.const(t)

    def addr(self):
        a = self.r.randrange(0, WINDOW + 1) if self.r.random() < 0.97 else self.val(I)
        if self.emitted:
            return [("const", L, a), ("op", "wrap")]
        if self.r.random() < 0.3:
            return self.push(I) + [("const", I, self.r.choice([31, 63, 15])), ("op", "i.and")]
        return [("const", I, a)]

    def off(self):
        return self.r.choice([0, 0, 0, self.r.randrange(8)])

    def again(self, c):
        """Counts local c down and leaves whether to go on."""
        return [("lget", c), ("const", L, 1), ("op", "l.sub"), ("lset", c), ("const", L, 0), ("lget", c), ("op", "l.lt_s")]

    def seq(self, _, want, labels):
        """Code for a block that starts with nothing on the stack and leaves what want says. labels, innermost last: (kind, type, counter)."""
        r, out, st = self.r, [], []
        for _ in range(r.randrange(1, 7)):
            if self.budget <= 0:
                break
            self.budget -= 1
            x = r.random()
            if x < 0.22:
                t = r.choice([I, L]); out += self.push(t); st.append(t)
            elif x < 0.50:
                n = r.choice(self.ops); _, _, args, res, _ = OPS[n]
                if n[2:] in ("div_s", "rem_s") and r.random() < 0.15:
                    b = 32 if args[0] == I else 64  # the quotient that does not fit
                    out += [("const", args[0], 1 << (b - 1)), ("const", args[0], (1 << b) - 1)]; st += args
                elif st[len(st) - len(args):] != args or len(st) < len(args):
                    for a in args:
                        out += self.push(a); st.append(a)
                out.append(("op", n)); st = st[:len(st) - len(args)] + [res]
            elif x < 0.58:
                n = r.choice(self.loads); out += self.addr() + [("load", n, self.off())]; st.append(LOADS[n][2])
            elif x < 0.67:
                n = r.choice(self.stores); out += self.addr() + self.push(STORES[n][2]) + [("store", n, self.off())]
            elif x < 0.73 and st:
                ls = [i for i, t in enumerate(self.locals) if t == st[-1] and i not in self.counters]
                if ls:
                    if not self.emitted and r.random() < 0.4:
                        out.append(("ltee", r.choice(ls)))
                    else:
                        out.append(("lset", r.choice(ls))); st.pop()
            elif x < 0.75 and not self.emitted and st:
                out.append(("gset", 0 if st[-1] == I else 1)); st.pop()
            elif x < 0.77 and not self.emitted:
                t = r.choice([I, L]); out += self.push(t) + self.push(t) + self.push(I) + [("select",)]; st.append(t)
            elif x < 0.79 and st:
                out.append(("drop",)); st.pop()
            elif x < 0.83 and self.k + 1 < len(self.types):
                f = r.randrange(self.k + 1, len(self.types))
                for a in self.types[f][0]:
                    out += self.push(a)
                out.append(("call", 1 + f)); st.append(self.types[f][1])
            elif x < 0.85:
                for _ in range(2):
                    p, n = r.randrange(0, WINDOW - 8), r.choice([0, 1, 3, 8])
                    if r.random() < 0.06:
                        p = r.randrange(WINDOW + 4)
                    if n == 0 and r.random() < 0.5:
                        p = self.val(I)
                    out += [("const", L, p), ("op", "wrap"), ("const", L, n), ("op", "wrap")]
                out.append(("call", 0))
            elif x < 0.97 and len(labels) < 6:
                out += self.nest(st, labels)
            elif len(labels) > 1 or r.random() < 0.3:
                out += self.jump(st, labels, False)
        x = r.random()
        if x < 0.12:
            return out + self.jump(st, labels, True)
        if x < 0.13:
            return out + [("unreachable",)]
        if want and st and st[-1] == want and len(st) == 1:
            return out
        out += [("drop",)] * len(st)
        return out + (self.push(want) if want else [])

    def nest(self, st, labels):
        r = self.r
        t = None if self.emitted or r.random() < 0.5 else r.choice([I, L])
        kind = r.choice(["block", "loop", "if"] if sum(l[0] == "loop" for l in labels) < 2 else ["block", "if"])
        if kind == "block":
            out = [("block", t, self.seq([], t, labels + [("block", t, None)]))]
        elif kind == "loop":
            self.locals.append(L); c = len(self.locals) - 1; self.counters.add(c)
            out = [("const", L, r.randrange(1, 5)), ("lset", c), ("loop", t, self.seq([], t, labels + [("loop", None, c)]))]
        else:
            lab = labels + [("block", t, None)]
            out = self.push(I) + [("if", t, self.seq([], t, lab), self.seq([], t, lab))]
        if t:
            st.append(t)
        return out

    def jump(self, st, labels, last):
        """A branch. The stack may hold more than the label takes: a branch leaves the rest behind. If last, it is not one that may go on."""
        r = self.r
        ok = [(d, l) for d, l in enumerate(reversed(labels)) if not (self.emitted and l[0] == "func")]
        if last and not self.emitted and r.random() < 0.15:
            fs = [f for f in range(self.k + 1, len(self.types)) if self.types[f][1] == labels[0][1]]
            if fs:
                f = r.choice(fs)
                return sum((self.push(a) for a in self.types[f][0]), []) + [("tailcall", 1 + f)]
        if last and (not ok or r.random() < 0.3):
            return self.push(labels[0][1]) + [("return",)]
        if not ok:
            return []
        d, (kind, t, c) = r.choice(ok)
        arg = self.push(t) if t else []
        if kind == "loop":
            go = self.again(c) + [("brif", d)]
            return go + (self.push(labels[0][1]) + [("return",)] if last else [])
        if not last:
            return arg + self.push(I) + [("brif", d)] + ([("drop",)] if t else [])
        same = [e for e, l in ok if l[0] != "loop" and l[1] == t]
        if not self.emitted and r.random() < 0.5:
            return arg + self.push(I) + [("brtable", [r.choice(same) for _ in range(r.randrange(4))], r.choice(same))]
        return arg + [("br", d)]


def count_uses(code, c):
    for x in code:
        c[x[1] if x[0] in ("op", "load", "store") else x[0] + ("" if x[0] not in ("block", "loop", "if") else " value" if x[1] else "")] += 1
        for y in x[2:]:
            if isinstance(y, list) and x[0] in ("block", "loop", "if"):
                count_uses(y, c)


def binary(code):
    out = b""
    for x in code:
        k = x[0]
        if k == "const":
            out += bytes([0x41 if x[1] == I else 0x42]) + sleb(signed(x[2], 32 if x[1] == I else 64))
        elif k == "op":
            out += OPS[x[1]][0]
        elif k in ("load", "store"):
            out += bytes([(LOADS if k == "load" else STORES)[x[1]][0], 0]) + uleb(BASE + x[2])
        elif k in ("lget", "lset", "ltee", "gget", "gset", "call", "tailcall", "br", "brif"):
            out += bytes([{"tailcall": 0x12, "lget": 0x20, "lset": 0x21, "ltee": 0x22, "gget": 0x23, "gset": 0x24, "call": 0x10, "br": 0x0C, "brif": 0x0D}[k]]) + uleb(x[1])
        elif k in ("block", "loop"):
            out += bytes([0x02 if k == "block" else 0x03, BT[x[1]] if x[1] else 0x40]) + binary(x[2]) + b"\x0b"
        elif k == "if":
            out += bytes([0x04, BT[x[1]] if x[1] else 0x40]) + binary(x[2]) + b"\x05" + binary(x[3]) + b"\x0b"
        elif k == "brtable":
            out += b"\x0e" + uleb(len(x[1])) + b"".join(map(uleb, x[1])) + uleb(x[2])
        else:
            out += bytes([{"return": 0x0F, "drop": 0x1A, "select": 0x1B, "unreachable": 0x00}[k]])
    return out


def section(n, items):
    body = uleb(len(items)) + b"".join(items)
    return bytes([n]) + uleb(len(body)) + body


def module(g):
    def ftype(ps, res):
        return b"\x60" + uleb(len(ps)) + bytes(BT[p] for p in ps) + (b"\x01" + bytes([BT[res]]) if res else b"\x00")

    def body(ls, code):
        b = uleb(len(ls)) + b"".join(b"\x01" + bytes([BT[t]]) for t in ls) + binary(code) + b"\x0b"
        return uleb(len(b)) + b
    name = lambda s: uleb(len(s)) + s.encode()  # noqa: E731
    n = len(g.funcs)
    return (b"\0asm\x01\0\0\0" + section(1, [ftype([I] * 4, None)] + [ftype(ps, r) for ps, r, _, _ in g.funcs])
            + section(2, [name("env") + name("h") + b"\x00\x00"]) + section(3, [uleb(1 + k) for k in range(n)]) + section(5, [b"\x00\x01"])
            + section(6, [bytes([BT[t], 1]) + binary([("const", t, v)]) + b"\x0b" for t, v in g.globals])
            + section(7, [name("f") + b"\x00\x01", name("m") + b"\x02\x00", name("g0") + b"\x03\x00", name("g1") + b"\x03\x01"])
            + section(10, [body(ls, c) for _, _, ls, c in g.funcs])
            + section(11, [b"\x00" + binary([("const", I, BASE)]) + b"\x0b" + uleb(WINDOW) + bytes(g.mem)]))


def hol(code):
    out = []
    for x in code:
        k = x[0]
        bt = (lambda t: f"(BlkVal ({HT[t]}))" if t else "BlkNil")
        if k == "const":
            out.append(f"Numeric (N_const{32 if x[1] == I else 64} Int {x[2]}w)")
        elif k == "op":
            out.append(OPS[x[1]][1])
        elif k == "load":
            out.append(f"MemRead ({LOADS[x[1]][1]} {x[2]}w 0w)")
        elif k == "store":
            out.append(f"MemWrite ({STORES[x[1]][1]} {x[2]}w 0w)")
        elif k in ("lget", "lset", "ltee", "gget", "gset"):
            out.append(f"Variable ({dict(lget='LocalGet', lset='LocalSet', ltee='LocalTee', gget='GlobalGet', gset='GlobalSet')[k]} {x[1]}w)")
        elif k in ("block", "loop"):
            out.append(f"{k.capitalize()} {bt(x[1])} {hol(x[2])}")
        elif k == "if":
            out.append(f"If {bt(x[1])} {hol(x[2])} {hol(x[3])}")
        elif k == "brtable":
            out.append(f"BrTable [{';'.join(f'{d}w' for d in x[1])}] {x[2]}w")
        elif k == "tailcall":
            out.append(f"ReturnCall {x[1] - 1}w")
        elif k in ("call", "br", "brif"):
            out.append(f"{dict(call='Call', br='Br', brif='BrIf')[k]} {x[1]}w")
        else:
            out.append({"return": "Return", "drop": "Parametric Drop", "select": "Parametric Select", "unreachable": "Unreachable"}[k])
    return "[" + "; ".join(out) + "]"


def hol_program(g):
    ty = lambda t: HT[t]  # noqa: E731
    ts = "; ".join(f"([{'; '.join(map(ty, ps))}], [{ty(r)}])" for ps, r, _, _ in g.funcs)
    fs = "; ".join(f"<| ftype := {k}w; locals := [{'; '.join(map(ty, ls))}]; body := {hol(c)} |>" for k, (_, _, ls, c) in enumerate(g.funcs))
    gs = "; ".join(f"I{32 if t == I else 64} {v}w" for t, v in g.globals)
    return f"run_wasm [{ts}] [{fs}] [{gs}] [{';'.join(map(str, g.mem))}] [Call 1w]"


NODE = r"""
const fs = require("fs"), BASE = 65472;
for (const [k, hex] of JSON.parse(fs.readFileSync(process.argv[2], "utf8"))) {
  let inst, calls = 0; class Final extends Error {}; class Bad extends Error {};
  const h = (p1, l1, p2, l2) => {
    p1 >>>= 0; l1 >>>= 0; p2 >>>= 0; l2 >>>= 0;
    const m = new Uint8Array(inst.exports.m.buffer);
    if ((l1 && p1 + l1 > 64) || (l2 && p2 + l2 > 64)) throw new Bad();
    const conf = l1 ? Array.from(m.slice(BASE + p1, BASE + p1 + l1)) : [];
    if (conf[0] === 7) throw new Final();
    calls++;
    if (l1) { const d = l1 + conf.reduce((a, b) => a + b, 0); for (let i = 0; i < l2; i++) m[BASE + p2 + i] = (m[BASE + p2 + i] + d) & 255; }
  };
  let r, v = [], why = "";
  try {
    inst = new WebAssembly.Instance(new WebAssembly.Module(Buffer.from(hex, "hex")), { env: { h } });
  } catch (e) { console.log(JSON.stringify([k, "invalid module: " + e.message])); continue; }
  try { const x = inst.exports.f(); r = 0; v = [typeof x === "bigint" ? ["64", BigInt.asUintN(64, x).toString()] : ["32", (x >>> 0).toString()]]; }
  catch (e) { if (e instanceof Final) r = 2; else if (e instanceof Bad) { r = 1; why = "host array out of bounds"; } else if (e instanceof WebAssembly.RuntimeError) { r = 1; why = e.message; } else throw e; }
  const m = new Uint8Array(inst.exports.m.buffer);
  if (m.slice(0, BASE).some((b) => b)) r = "wrote outside";
  console.log(JSON.stringify([k, r, v, [["32", (inst.exports.g0.value >>> 0).toString()], ["64", BigInt.asUintN(64, inst.exports.g1.value).toString()]], Array.from(m.slice(BASE)), calls, why]));
}
"""


def parse(line):
    """(res,[(32,5)],[(32,0);(64,1)],[1;2;...],calls)"""
    m = re.fullmatch(r"\((\d+),\[(.*?)\],\[(.*?)\],\[([\d;]*)\],(\d+)\)", line)
    if not m:
        return None
    pairs = lambda s: [list(p) for p in re.findall(r"\((\d+),(\d+)\)", s)]  # noqa: E731
    return [int(m[1]), pairs(m[2]), pairs(m[3]), [int(b) for b in m[4].split(";")], int(m[5])]


def programs(seed, count, emitted):
    return [Gen(random.Random(f"{seed}:{emitted}:{k}"), emitted) for k in range(count)]


def engine(progs, tmp):
    """Runs the programs in node: for each, [how it ended, results, globals, memory, host calls], and why each trapped."""
    with open(os.path.join(tmp, "mods.json"), "w") as f:
        json.dump([[k, module(g).hex()] for k, g in enumerate(progs)], f)
    with open(os.path.join(tmp, "node.js"), "w") as f:
        f.write(NODE)
    node = subprocess.run(["node", os.path.join(tmp, "node.js"), os.path.join(tmp, "mods.json")], capture_output=True, text=True)
    if node.returncode != 0:
        sys.exit("FAIL node: " + node.stderr[-1500:])
    runs = [json.loads(x) for x in node.stdout.splitlines()]
    return {r[0]: r[1:6] for r in runs}, collections.Counter(r[6] for r in runs if len(r) > 6 and r[6])


def semantics(progs, tmp):
    """Evaluates the programs in HOL, and returns what it printed."""
    with open(os.path.join(tmp, "programs.sml"), "w") as f:
        f.write(open(os.path.join(HERE, "run.sml")).read() + hol_runs(progs))
    cmd = shlex.split(os.environ.get("HOL_RUN", "")) + [os.path.join(os.environ["HOLDIR"], "bin", "hol"), "--maxheap", "4000M"]
    with open(os.path.join(tmp, "programs.sml")) as i, open(os.path.join(tmp, "hol.log"), "w") as o:
        subprocess.run(cmd, stdin=i, stdout=o, stderr=subprocess.STDOUT, cwd=HERE)
    return open(os.path.join(tmp, "hol.log"), errors="replace").read()


def hol_runs(progs):
    return "".join(f"val _ = go ({k}, ‘{hol_program(g)}’);\n" for k, g in enumerate(progs))


def compare(progs, ran, log, emitted, show=8):
    """Prints how the runs compare. Returns the programs that differ, and whether the test passed."""
    got = {int(m[1]): parse(m[2]) or m[2][:300] for m in re.finditer(r"^RESULT (\d+) (.*)$", log, re.M)}
    want, why = ran
    if len(got) != len(progs):
        print(f"FAIL HOL gave {len(got)} results for {len(progs)} programs; its output ends:\n{log[-1500:]}")
        return [], False
    bad, ends, uses = [], collections.Counter(), collections.Counter()
    for k, g in enumerate(progs):
        ends[str(want[k][0])] += 1
        c = collections.Counter()
        for _, _, _, code in g.funcs:
            count_uses(code, c)
        uses.update(c)
        a, b = got.get(k), want[k]
        # When a run does not return, the semantics keeps what was on the stack, which nothing can see.
        if isinstance(a, list) and a[0] != 0:
            a = [a[0], []] + a[2:]
        if a != b:
            bad.append((k, a, b, c))
    need = [n for n in OPS if OPS[n][4] or not emitted] + [n for t in (LOADS, STORES) for n in t if t[n][3] or not emitted] + [
        "block", "loop", "if", "br", "brif", "return", "call", "drop", "lget", "lset", "unreachable"]
    if not emitted:
        need += ["block value", "loop value", "if value", "brtable", "select", "ltee", "gget", "gset", "tailcall"]
    traps = ["memory access out of bounds", "unreachable", "host array out of bounds"] + (
        [] if emitted else ["divide by zero", "remainder by zero", "divide result unrepresentable"])
    missing = [n for n in need if uses[n] == 0] + [f"a trap by {t}" for t in traps if why[t] == 0]
    what = "with only what pan_to_wasm emits" if emitted else "with every instruction"
    print(f"{len(progs)} programs {what}; ended (0 result, 1 trap, 2 by the host): {dict(sorted(ends.items()))}; {sum(uses.values())} instructions; traps: {dict(sorted(why.items()))}")
    if missing:
        print("FAIL never generated: " + ", ".join(missing))
    if bad:
        print(f"FAIL {len(bad)} differ")
        for k, a, b, _ in bad[:show]:
            print(f"  program {k}\n    semantics {str(a)[:260]}\n    engine    {str(b)[:260]}")
    elif not missing:
        print("PASS the semantics and the engine agree on every program")
    return bad, not bad and not missing


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=3000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--emitted", action="store_true")
    ap.add_argument("--keep")
    args = ap.parse_args()
    progs = programs(args.seed, args.count, args.emitted)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = args.keep or tmp
        os.makedirs(tmp, exist_ok=True)
        ran = engine(progs, tmp)
        return 0 if compare(progs, ran, semantics(progs, tmp), args.emitted)[1] else 1


if __name__ == "__main__":
    sys.exit(main())
