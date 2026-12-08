#!/usr/bin/env python3
"""Random modules of wasmCore's subset, for comparing the semantics with a real engine.

gen.py SEED COUNT OUTDIR writes, for each test k:
  OUTDIR/tK.wat    the module: one memory page, exported as "mem"; the import env.h (i64, i64) -> i64; the export "t"
  OUTDIR/tests.json   the arguments of each call
  OUTDIR/hol_tests.sml   the same functions as wasmCore terms, and the calls, for run_hol.sml

Every function is valid: the generator tracks the operand stack's types, so the engine never refuses one. Memory accesses use
addresses near 0 and near the end of the page, with offsets that sometimes pass it, so traps on bounds are exercised; the windows
[0, 128) and [65408, 65536) are compared, and nothing outside them is ever written. Divisions get random operands, so they trap
sometimes. Loops are bounded by a counter local that nothing else writes.
"""
import json
import random
import sys

I32, I64 = "i32", "i64"
MASK = {I32: (1 << 32) - 1, I64: (1 << 64) - 1}

# Locals: 0, 1 params i64; 2 param i32; 3, 4 i64; 5, 6 i32; 7.. loop counters (i32).
LOC = {0: I64, 1: I64, 2: I32, 3: I64, 4: I64, 5: I32, 6: I32}
NCOUNT = 3
COUNTERS = [7 + i for i in range(NCOUNT)]

BINOPS = ["add", "sub", "mul", "div_u", "div_s", "rem_u", "rem_s", "and", "or", "xor", "shl", "shr_u", "shr_s"]
HOL_BIN = {"add": "Add", "sub": "Sub", "mul": "Mul", "div_u": "DivU", "div_s": "DivS", "rem_u": "RemU", "rem_s": "RemS",
           "and": "And", "or": "Or", "xor": "Xor", "shl": "Shl", "shr_u": "ShrU", "shr_s": "ShrS"}
RELOPS = ["eq", "ne", "lt_u", "lt_s", "gt_u", "gt_s", "le_u", "le_s", "ge_u", "ge_s"]
HOL_REL = {"eq": "Eq", "ne": "Ne", "lt_u": "LtU", "lt_s": "LtS", "gt_u": "GtU", "gt_s": "GtS", "le_u": "LeU", "le_s": "LeS",
           "ge_u": "GeU", "ge_s": "GeS"}
HT = {I32: "T_i32", I64: "T_i64"}


class Ins:
    """One instruction: its text and its wasmCore term. Structured ones hold their bodies."""

    def __init__(self, wat, hol, kind=None, body=None, body2=None):
        self.wat, self.hol, self.kind, self.body, self.body2 = wat, hol, kind, body, body2


def hword(v, t):
    return f"I32 {v & MASK[I32]}w" if t == I32 else f"I64 {v & MASK[I64]}w"


def const(t, v):
    v &= MASK[t]
    sv = v - (1 << (32 if t == I32 else 64)) if v >> (31 if t == I32 else 63) else v
    return Ins(f"{t}.const {sv}", f"Const ({hword(v, t)})")


def interesting(t, rnd):
    n = 32 if t == I32 else 64
    pool = [0, 1, 2, 3, 7, 8, 31, 32, 33, 63, 64, 65, 255, 256, 65535, 1 << (n - 1), (1 << (n - 1)) - 1, (1 << n) - 1,
            (1 << n) - 2, 0x80, 0x8000, 0x80000000, 0xFFFFFFFF, 0x100000000]
    return rnd.choice(pool) if rnd.random() < 0.6 else rnd.getrandbits(n)


class Gen:
    def __init__(self, rnd):
        self.rnd = rnd
        self.labels = []          # enclosing labels, innermost last: (kind, result type or None)
        self.counters_used = 0

    # ---- expressions: lists of Ins leaving one value of type t ----

    def addr(self):
        r = self.rnd
        if r.random() < 0.9:
            # inside a window, whatever the width: [0, 128) or [65408, 65536)
            a = r.choice([0, 1, 3, 8, 16, 24, 40, 56, 64, 100, 65408, 65430, 65472, 65500, 65520])
            off = r.choice([0, 0, 0, 1, 2, 4, 7, 8, 16])
        else:
            # at the end of memory: in bounds or not, by the width and the offset
            a = r.choice([65528, 65530, 65532, 65535, 65536, 65540, 0xFFFFFFF8, 0xFFFFFFFF])
            off = r.choice([0, 0, 1, 4, 8])
        return [const(I32, a)], off

    def expr(self, t, d):
        r = self.rnd
        if d <= 0:
            choice = r.choice(["const", "local"])
        else:
            choice = r.choice(["const", "const", "local", "bin", "bin", "bin", "bin", "rel", "eqz", "ext", "cvt", "load", "select",
                               "call", "block", "if"])
        if choice == "const":
            return [const(t, interesting(t, r))]
        if choice == "local":
            xs = [x for x, ty in LOC.items() if ty == t]
            x = r.choice(xs)
            return [Ins(f"local.get {x}", f"LocalGet {x}")]
        if choice == "bin":
            op = r.choice(BINOPS)
            if op in ("div_u", "div_s", "rem_u", "rem_s") and r.random() < 0.6:
                op = r.choice(BINOPS)
            return self.expr(t, d - 1) + self.expr(t, d - 1) + [Ins(f"{t}.{op}", f"Binop {HT[t]} {HOL_BIN[op]}")]
        if choice == "rel":
            if t != I32:
                return self.expr(t, d)
            u = r.choice([I32, I64])
            op = r.choice(RELOPS)
            return self.expr(u, d - 1) + self.expr(u, d - 1) + [Ins(f"{u}.{op}", f"Relop {HT[u]} {HOL_REL[op]}")]
        if choice == "eqz":
            if t != I32:
                return self.expr(t, d)
            u = r.choice([I32, I64])
            return self.expr(u, d - 1) + [Ins(f"{u}.eqz", f"Eqz {HT[u]}")]
        if choice == "ext":
            if t == I32:
                e = r.choice([("extend8_s", "Ext8S"), ("extend16_s", "Ext16S")])
            else:
                e = r.choice([("extend8_s", "Ext8S"), ("extend16_s", "Ext16S"), ("extend32_s", "Ext32S")])
            return self.expr(t, d - 1) + [Ins(f"{t}.{e[0]}", f"Extend {HT[t]} {e[1]}")]
        if choice == "cvt":
            if t == I32:
                return self.expr(I64, d - 1) + [Ins("i32.wrap_i64", "Cvt WrapI64")]
            c = r.choice([("i64.extend_i32_u", "Cvt ExtendI32U"), ("i64.extend_i32_s", "Cvt ExtendI32S")])
            return self.expr(I32, d - 1) + [Ins(c[0], c[1])]
        if choice == "load":
            a, off = self.addr()
            if t == I32:
                k = r.choice([("i32.load", "Load T_i32", None), ("i32.load8_s", "LoadN T_i32 8 S", None),
                              ("i32.load8_u", "LoadN T_i32 8 U", None), ("i32.load16_s", "LoadN T_i32 16 S", None),
                              ("i32.load16_u", "LoadN T_i32 16 U", None)])
            else:
                k = r.choice([("i64.load", "Load T_i64", None), ("i64.load8_s", "LoadN T_i64 8 S", None),
                              ("i64.load8_u", "LoadN T_i64 8 U", None), ("i64.load16_s", "LoadN T_i64 16 S", None),
                              ("i64.load16_u", "LoadN T_i64 16 U", None), ("i64.load32_s", "LoadN T_i64 32 S", None),
                              ("i64.load32_u", "LoadN T_i64 32 U", None)])
            return a + [Ins(f"{k[0]} offset={off}", f"{k[1]} {off}")]
        if choice == "select":
            return self.expr(t, d - 1) + self.expr(t, d - 1) + self.expr(I32, d - 1) + [Ins("select", "Select")]
        if choice == "call":
            if t != I64:
                return self.expr(t, d)
            return self.expr(I64, d - 1) + self.expr(I64, d - 1) + [Ins("call 0", "Call 0")]
        if choice == "block":
            # block (result t): statements, then a value, maybe a br_if that carries an earlier value out
            self.labels.append(("block", t))
            body = self.stmts(d - 1, 2)
            if r.random() < 0.5:
                body += self.expr(t, d - 1) + self.expr(I32, d - 1) + [Ins("br_if 0", "BrIf 0"), Ins("drop", "Drop")]
            body += self.expr(t, d - 1)
            self.labels.pop()
            return [Ins(f"block (result {t})", f"Block (BVal {HT[t]})", "block", body)]
        if choice == "if":
            cond = self.expr(I32, d - 1)
            self.labels.append(("if", t))
            b1 = self.stmts(d - 1, 1) + self.expr(t, d - 1)
            b2 = self.stmts(d - 1, 1) + self.expr(t, d - 1)
            self.labels.pop()
            return cond + [Ins(f"if (result {t})", f"If (BVal {HT[t]})", "if", b1, b2)]
        raise AssertionError(choice)

    # ---- statements: lists of Ins leaving nothing ----

    def stmt(self, d):
        r = self.rnd
        kinds = ["set", "set", "set", "tee", "store", "store", "store", "drop", "nop"]
        if d > 0:
            kinds += ["block", "loop", "brtable"]
        # branches to enclosing labels that take no value
        if any(k[1] is None and k[0] != "loop" for k in self.labels):
            kinds += ["br_if", "br_if", "br"]
        if r.random() < 0.02:
            kinds.append("unreachable")
        k = r.choice(kinds)
        if k == "set":
            x = r.choice(list(LOC))
            return self.expr(LOC[x], d) + [Ins(f"local.set {x}", f"LocalSet {x}")]
        if k == "tee":
            x = r.choice(list(LOC))
            return self.expr(LOC[x], d) + [Ins(f"local.tee {x}", f"LocalTee {x}"), Ins("drop", "Drop")]
        if k == "store":
            a, off = self.addr()
            t = r.choice([I32, I64])
            if t == I32:
                s = r.choice([("i32.store", "Store T_i32"), ("i32.store8", "StoreN T_i32 8"), ("i32.store16", "StoreN T_i32 16")])
            else:
                s = r.choice([("i64.store", "Store T_i64"), ("i64.store8", "StoreN T_i64 8"),
                              ("i64.store16", "StoreN T_i64 16"), ("i64.store32", "StoreN T_i64 32")])
            return a + self.expr(t, d) + [Ins(f"{s[0]} offset={off}", f"{s[1]} {off}")]
        if k == "drop":
            return self.expr(r.choice([I32, I64]), d) + [Ins("drop", "Drop")]
        if k == "nop":
            return [Ins("nop", "Nop")]
        if k == "unreachable":
            return [Ins("unreachable", "Unreachable")]
        if k in ("br", "br_if"):
            # never to a loop's label: that would go round without the counter
            ls = [i for i, lab in enumerate(reversed(self.labels)) if lab[1] is None and lab[0] != "loop"]
            l = r.choice(ls)
            if k == "br":
                # a br ends the sequence it is in; values left below it are discarded by the rule
                return self.expr(r.choice([I32, I64]), 0) + [Ins(f"br {l}", f"Br {l}")]
            return self.expr(I32, d) + [Ins(f"br_if {l}", f"BrIf {l}")]
        if k == "block":
            self.labels.append(("block", None))
            body = self.stmts(d - 1, 3)
            self.labels.pop()
            return [Ins("block", "Block BNone", "block", body)]
        if k == "brtable":
            n = r.randint(1, 3)
            for _ in range(n):
                self.labels.append(("block", None))
            targets = [r.randint(0, n - 1) for _ in range(r.randint(0, 4))]
            default = r.randint(0, n - 1)
            inner = self.expr(I32, 1) + [Ins("br_table " + " ".join(str(t) for t in targets + [default]),
                                              f"BrTable [{'; '.join(str(t) for t in targets)}] {default}")]
            node = inner
            for j in range(n):
                self.labels.pop()
                node = [Ins("block", "Block BNone", "block", node)] + (self.stmts(d - 1, 1) if j < n - 1 else [])
            return node
        if k == "loop":
            if self.counters_used >= NCOUNT:
                return [Ins("nop", "Nop")]
            c = COUNTERS[self.counters_used]
            self.counters_used += 1
            init = [const(I32, r.randint(1, 4)), Ins(f"local.set {c}", f"LocalSet {c}")]
            self.labels.append(("block", None))
            self.labels.append(("loop", None))
            body = self.stmts(d - 1, 2) + [Ins(f"local.get {c}", f"LocalGet {c}"), const(I32, 1),
                                         Ins("i32.sub", "Binop T_i32 Sub"), Ins(f"local.tee {c}", f"LocalTee {c}"),
                                         Ins("br_if 0", "BrIf 0")]
            self.labels.pop()
            self.labels.pop()
            self.counters_used -= 1
            return init + [Ins("block", "Block BNone", "block", [Ins("loop", "Loop BNone", "loop", body)])]
        raise AssertionError(k)

    def stmts(self, d, n):
        out = []
        for _ in range(self.rnd.randint(0, n)):
            s = self.stmt(d)
            out += s
            if any(i.wat.startswith("br ") for i in s):
                break
        return out


def wat_of(ins, ind="    "):
    out = []
    for i in ins:
        if i.kind in ("block", "loop"):
            out.append(ind + i.wat)
            out += wat_of(i.body, ind + "  ")
            out.append(ind + "end")
        elif i.kind == "if":
            out.append(ind + i.wat)
            out += wat_of(i.body, ind + "  ")
            out.append(ind + "else")
            out += wat_of(i.body2, ind + "  ")
            out.append(ind + "end")
        else:
            out.append(ind + i.wat)
    return out


def hol_of(ins):
    parts = []
    for i in ins:
        if i.kind in ("block", "loop"):
            parts.append(f"{i.hol} [{hol_of(i.body)}]")
        elif i.kind == "if":
            parts.append(f"{i.hol} [{hol_of(i.body)}] [{hol_of(i.body2)}]")
        else:
            parts.append(i.hol)
    return "; ".join(parts)


def main():
    seed, count, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    rnd = random.Random(seed)
    calls = []
    hol = ["val tests = ["]
    for k in range(count):
        g = Gen(rnd)
        g.labels.append(("func", I64))
        body = g.stmts(3, 5) + g.expr(I64, 3)
        locals_decl = "(local i64 i64 i32 i32" + " i32" * NCOUNT + ")"
        wat = ['(module',
               '  (import "env" "h" (func $h (param i64 i64) (result i64)))',
               '  (memory (export "mem") 1)',
               f'  (func (export "t") (param i64 i64 i32) (result i64) {locals_decl}'] + wat_of(body) + ['  ))']
        with open(f"{out}/t{k}.wat", "w") as f:
            f.write("\n".join(wat) + "\n")
        args = [interesting(I64, rnd), interesting(I64, rnd), interesting(I32, rnd)]
        calls.append(args)
        hol.append(("  " if k == 0 else " ,") +
                   f"({k}, ``[{hol_of(body)}]``, ``[I64 {args[0]}w; I64 {args[1]}w; I32 {args[2]}w]``)")
    hol.append("];")
    with open(f"{out}/tests.json", "w") as f:
        json.dump([[str(a) for a in c] for c in calls], f)
    with open(f"{out}/hol_tests.sml", "w") as f:
        f.write("\n".join(hol) + "\n")


if __name__ == "__main__":
    main()
