#!/usr/bin/env python3
"""Conformance vectors for the v128 module, in conformance.py's line format, kept apart from its vectors so that those stay the ones
tests/golden.py has answers for. A program sees the vector registers only through vstore and extract, so every vector ends by storing
them to memory, whose hash the final state includes.

usage: simd.py --ref BIN --vm BIN [--vm BIN ...]
"""

import argparse
import random
import sys

from conformance import ins, li, load_constant, to_line, run_bin, compare, FLOAT_EDGES, SINGLE_EDGES

VINT, VFLT, VBIT, VMOV, VLOAD, VSTORE = 128, 129, 130, 131, 132, 133
V128 = 4          # module_on in hol/machineScript.sml: bit 2
F64 = 1
BOTH = V128 | F64
LANE_BYTES = [1, 2, 4, 8]
INT_OPS = range(9)        # add sub mul shl shr sra eq lts ltu
FLT_OPS = range(8)        # add sub mul div sqrt lt le eq
BIT_OPS = range(5)        # and or xor andn sel
MOV_OPS = range(6)        # copy splat extract insert shuf swz
INT_EDGES = [0, 1, 2, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 2**63 - 1, 2**63,
             2**64 - 1, 0x0123456789ABCDEF, 0xFEDCBA9876543210, 0x8000800080008000, 0x7F807F807F807F80]
MEM = 128          # every vector: 128 bytes of memory, operands from 0, results stored from 64


def vins(op, a=0, b=0, c=0, f0=0, f1=0, f2=0, f3=0):
    return ins(op, a, b, c, f0 | (f1 << 8) | (f2 << 16) | (f3 << 24))


def store_words(words, at=0):
    """Memory from at := the 64-bit words, through r1 and r2."""
    code = b""
    for i, w in enumerate(words):
        code += load_constant(1, w) + li(2, at + 8 * i) + ins(35, 1, 2)
    return code


def load_vregs(n=4):
    """v0 .. v(n-1) := the 16-byte blocks of memory from 0."""
    return b"".join(li(3, 16 * i) + vins(VLOAD, i, 3) for i in range(n))


def dump(regs, at=64):
    """The vector registers named, stored from at, 16 bytes apart, then halt r0."""
    code = b""
    for j, v in enumerate(regs):
        code += li(3, at + 16 * j) + vins(VSTORE, v, 3)
    return code + ins(1, 0)


def directed():
    out = []
    rng = random.Random(20261208)
    operands = [rng.choice(INT_EDGES) for _ in range(8)]
    pattern = [w for w in INT_EDGES[:8]]
    pre = store_words(operands)
    pre2 = store_words(pattern)
    # Every integer operation on every lane type, valid or not, on two operand sets.
    for words in (pre, pre2):
        for f0 in range(10):
            for f1 in range(5):
                for f2 in [0, 1, 7, 8, 15, 16, 31, 32, 63, 64]:
                    if f2 and f0 not in (3, 4, 5) and f2 != 1:
                        continue
                    c = 0 if f0 in (3, 4, 5) else 2
                    code = words + load_vregs(3) + vins(VINT, 3, 1, c, f0, f1, f2) + dump([3, 1])
                    out.append((MEM, 400, 0, code, V128))
    # Floats: each operation on each lane type, every pair of edges in some lane.
    fwords = []
    edges = FLOAT_EDGES
    for i in range(0, len(edges) - 1, 2):
        fwords.append([edges[i], edges[i + 1], edges[-1 - i], edges[(i * 7) % len(edges)]])
    singles = [x & 0xFFFFFFFF for x in SINGLE_EDGES]
    for i in range(0, len(singles), 4):
        quad = (singles + singles)[i:i + 4]
        quad2 = (singles + singles)[i + 5:i + 9]
        fwords.append([quad[0] | (quad[1] << 32), quad[2] | (quad[3] << 32), quad2[0] | (quad2[1] << 32), quad2[2] | (quad2[3] << 32)])
    for fw in fwords:
        words = store_words(fw)
        for f0 in range(9):
            for f1 in range(3):
                c = 0 if f0 == 4 else 1
                out.append((MEM, 400, 0, words + load_vregs(2) + vins(VFLT, 2, 0, c, f0, f1) + dump([2]), BOTH))
    # Invalid float encodings: sqrt with c set, a count byte, a register out of range.
    out.append((MEM, 400, 0, pre + load_vregs(2) + vins(VFLT, 2, 0, 1, 4, 1) + dump([2]), BOTH))
    out.append((MEM, 400, 0, pre + load_vregs(2) + vins(VFLT, 2, 0, 1, 0, 1, 1) + dump([2]), BOTH))
    out.append((MEM, 400, 0, pre + load_vregs(2) + vins(VFLT, 2, 0, 16, 0, 1) + dump([2]), BOTH))
    # Bits, select included, where the destination is the mask.
    for words in (pre, pre2):
        for f0 in range(6):
            for f1 in (0, 1):
                out.append((MEM, 400, 0, words + load_vregs(3) + vins(VBIT, 0, 1, 2, f0, f1) + dump([0]), V128))
    # Moves.
    for words in (pre, pre2):
        base = words + load_vregs(3) + load_constant(5, 0x8899AABBCCDDEEFF)
        out.append((MEM, 400, 0, base + vins(VMOV, 3, 1) + dump([3]), V128))
        out.append((MEM, 400, 0, base + vins(VMOV, 3, 1, 0, 0, 1) + dump([3]), V128))
        for f1 in range(5):
            out.append((MEM, 400, 0, base + vins(VMOV, 3, 5, 0, 1, f1) + dump([3]), V128))
            for lane in [0, 1, 3, 7, 8, 15, 16]:
                out.append((MEM, 400, 0, base + vins(VMOV, 6, 1, 0, 2, f1, lane) + ins(1, 6), V128))
                out.append((MEM, 400, 0, base + vins(VMOV, 1, 5, 0, 3, f1, lane) + dump([1]), V128))
        for sel in [0, 0x1B, 0xE4, 0x55, 0xFF, 0x93]:
            out.append((MEM, 400, 0, base + vins(VMOV, 3, 1, 0, 4, 0, sel) + dump([3]), V128))
            out.append((MEM, 400, 0, base + vins(VMOV, 1, 1, 0, 4, 0, sel) + dump([1]), V128))
        # Swizzle by indices in and out of range, and with a, b and c the same register.
        idx = store_words([0x0F0E0D0C03020100, 0xFF80201110090807], 32)
        out.append((MEM, 400, 0, words + idx + load_vregs(3) + vins(VMOV, 3, 0, 2, 5) + dump([3]), V128))
        out.append((MEM, 400, 0, words + idx + load_vregs(3) + vins(VMOV, 2, 0, 2, 5) + dump([2]), V128))
        out.append((MEM, 400, 0, words + idx + load_vregs(3) + vins(VMOV, 2, 2, 2, 5) + dump([2]), V128))
        out.append((MEM, 400, 0, words + load_vregs(3) + vins(VMOV, 3, 0, 2, 5, 1) + dump([3]), V128))
        out.append((MEM, 400, 0, words + load_vregs(3) + vins(VMOV, 3, 0, 2, 6) + dump([3]), V128))
    # In-place operations: the destination is an input.
    for f0 in [0, 1, 2, 6, 7, 8]:
        out.append((MEM, 400, 0, pre + load_vregs(3) + vins(VINT, 1, 1, 1, f0, 1 if f0 == 2 else 2) + dump([1]), V128))
    # Every field of each opcode set where it may not be legal.
    for op in range(VINT, VSTORE + 1):
        for a, b, c, imm in [(16, 0, 0, 0), (0, 16, 0, 0), (0, 0, 16, 0), (0, 0, 0, 1 << 24), (255, 0, 0, 0), (0, 0, 1, 0)]:
            out.append((MEM, 20, 0, ins(op, a, b, c, imm) + ins(1, 0), BOTH))
    # Load and store bounds, on both sides of the end and with an address that wraps.
    for size in [0, 15, 16, 17, 32]:
        for base in [-16, -1, 0, 1, size - 17, size - 16, size - 15, size, size + 1]:
            for op in (VLOAD, VSTORE):
                out.append((size, 20, 0, li(1, -2) + vins(VMOV, 1, 1, 0, 1, 3) + li(2, base) + vins(op, 1, 2) + ins(1, 0), V128))
    for imm in [0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFF0]:
        out.append((MEM, 20, 0, li(2, 16) + ins(VLOAD, 1, 2, 0, imm) + dump([1]), V128))
    # The module gate: without v128 every vector opcode traps, vector floats need f64 too, and integers do not.
    for modules in [0, F64, V128, BOTH, 2, 2**64 - 1, 2**64 - 1 - V128, 2**64 - 1 - F64]:
        for code in [vins(VINT, 1, 1, 1), vins(VFLT, 1, 1, 1), vins(VBIT, 1, 1, 1), vins(VMOV, 1, 1), li(2, 0) + vins(VLOAD, 1, 2),
                     li(2, 0) + vins(VSTORE, 1, 2), vins(VMOV, 1, 1, 0, 2, 3, 1)]:
            out.append((MEM, 20, 0, code + ins(1, 1), modules))
    return out


def random_instr(rng):
    v = lambda: rng.randrange(16)
    roll = rng.random()
    if roll < 0.25:
        f0 = rng.randrange(9)
        f1 = rng.randrange(4) if rng.random() < 0.97 else rng.randrange(256)
        if f0 == 2 and rng.random() < 0.9:
            f1 = rng.choice([1, 2])
        if f0 in (3, 4, 5):
            return vins(VINT, v(), v(), 0, f0, f1, rng.randrange(8 * LANE_BYTES[f1 % 4]))
        return vins(VINT, v(), v(), v(), f0, f1)
    if roll < 0.40:
        f0 = rng.randrange(8)
        return vins(VFLT, v(), v(), 0 if f0 == 4 else v(), f0, rng.randrange(2))
    if roll < 0.50:
        return vins(VBIT, v(), v(), v(), rng.randrange(5))
    if roll < 0.70:
        f0 = rng.randrange(6)
        f1 = rng.randrange(4)
        if f0 == 0:
            return vins(VMOV, v(), v())
        if f0 == 1:
            return vins(VMOV, v(), v(), 0, 1, f1)
        if f0 in (2, 3):
            return vins(VMOV, v() % 14 if f0 == 2 else v(), v(), 0, f0, f1, rng.randrange(16 // LANE_BYTES[f1]))
        if f0 == 4:
            return vins(VMOV, v(), v(), 0, 4, 0, rng.randrange(256))
        return vins(VMOV, v(), v(), v(), 5)
    if roll < 0.78:
        return vins(rng.choice([VLOAD, VSTORE]), v(), 15, 0, rng.randrange(0, MEM - 15)) if rng.random() < 0.9 else \
            vins(rng.choice([VLOAD, VSTORE]), v(), v(), 0, rng.randrange(256))
    if roll < 0.90:
        return li(v() % 14, rng.choice([rng.randrange(-1000, 1000), *INT_EDGES[:12]]))
    if roll < 0.99:
        return ins(rng.choice([16, 17, 18, 21, 22, 23]), rng.randrange(14), v(), v())
    return bytes(rng.randrange(256) for _ in range(8))


def random_vector(rng):
    """Random words in memory, the vector registers loaded from them, then a run of mostly vector instructions. r15 is 0, the base
    of every load and store that should succeed."""
    words = [rng.choice(INT_EDGES + FLOAT_EDGES) if rng.random() < 0.5 else rng.getrandbits(64) for _ in range(16)]
    code = store_words(words) + li(15, 0) + load_vregs(8)
    code += b"".join(random_instr(rng) for _ in range(rng.randrange(1, 30)))
    code += dump(range(16), 128)
    return (MEM + 256, rng.choice([400, 2000]), 0, code, rng.choice([BOTH] * 9 + [V128]))


def generate(count, seed):
    rng = random.Random(seed)
    return directed() + [random_vector(rng) for _ in range(count)]


# Which of the module's operations finished without trapping, from the op lines a VM prints with -c: every opcode must.
SIMD_OPCODES = set(range(VINT, VSTORE + 1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", required=True)
    ap.add_argument("--vm", action="append", required=True)
    ap.add_argument("--count", type=int, default=1500)
    ap.add_argument("--seed", type=int, default=20261208)
    args = ap.parse_args()
    vectors = generate(args.count, args.seed)
    lines = [to_line(v) for v in vectors]
    text = "\n".join(lines) + "\n"
    ref = run_bin(args.ref, text)
    if ref.returncode != 0:
        print(f"FAIL reference runner exited {ref.returncode}\n{ref.stderr[:2000]}")
        return 1
    ok = True
    for binary in args.vm:
        got = run_bin(binary, text, ["-c"])
        if got.returncode != 0:
            print(f"FAIL {binary} exited {got.returncode}\n{got.stderr[:2000]}")
            ok = False
            continue
        ok = compare(binary + " (v128)", got.stdout, ref.stdout, lines) and ok
    endings = {}
    for l in ref.stdout.splitlines():
        endings[int(l.split()[0])] = endings.get(int(l.split()[0]), 0) + 1
    halted = endings.get(1, 0)
    print(f"v128 endings {dict(sorted(endings.items()))}")
    if halted < len(vectors) // 2:
        print(f"FAIL coverage: only {halted} of {len(vectors)} v128 vectors halted")
        ok = False
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
