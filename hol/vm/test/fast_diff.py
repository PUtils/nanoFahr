#!/usr/bin/env python3
"""Differential test of fast.pnk: random programs run by vm_prep and vm_fast (harness_fast.pnk) and by vm_step repeated (harness.pnk)
must end in the same state, registers and memory included. The programs aim at the edges of what vm_fast does itself: jumps to the last
instruction and just past it, jr through registers holding code_len - 1, code_len and code_len + 1, every width at the end of memory,
fields an instruction does not use set nonzero, register fields of 16 and more, the last instruction of each kind, and fuel running out
at every point. The conformance vectors in compare.py check vm_step against the reference; this checks vm_fast against vm_step.

usage: fast_diff.py --fast build/vmfasttest --step hol/vm/test/vmtest [--count N] [--seed S]
"""
import argparse
import os
import random
import struct
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tests"))
import conformance  # noqa: E402

ALU = [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29]
MEM = [32, 33, 34, 35, 36, 37, 38, 39]
WIDTH = {32: 1, 34: 1, 36: 2, 38: 2, 37: 4, 39: 4, 33: 8, 35: 8}


def ins(op, a=0, b=0, c=0, imm=0):
    return struct.pack("<BBBBI", op, a & 255, b & 255, c & 255, imm & 0xFFFFFFFF)


def instr(rng, length, mem_size):
    reg = lambda: rng.randrange(16)
    # Now and then a field out of place: a register of 16 or more, or a field the instruction does not use set.
    odd = rng.random() < 0.08
    bad = lambda: rng.choice([16, 17, 128, 255]) if odd else 0
    near = [length - 1, length, length + 1, 0, rng.randrange(length + 1)]
    roll = rng.random()
    if roll < 0.18:
        return ins(2, reg() if not odd else bad(), bad(), bad(),
                   rng.choice([*near, mem_size - 1, mem_size - 8, mem_size, -1, -8, 0x7FFFFFFF, -0x80000000,
                               rng.randrange(1 << 32)]))
    if roll < 0.40:
        return ins(rng.choice(ALU), reg(), reg(), reg() if not odd else bad(), rng.choice([0, 0, 0, 1]) if odd else 0)
    if roll < 0.45:
        return ins(3, reg(), reg(), bad(), rng.choice([0, 1]) if odd else 0)
    if roll < 0.65:
        op = rng.choice(MEM)
        n = WIDTH[op]
        return ins(op, reg(), reg(), bad(), rng.choice([0, 1, -1, n, -n, mem_size - n, mem_size - n + 1, mem_size, 0x7FFFFFFF]))
    if roll < 0.75:
        op = rng.choice([48, 49, 50])
        return ins(op, (0 if op == 48 else reg()) if not odd else bad(), bad(), bad(), rng.choice(near))
    if roll < 0.83:
        return ins(51, reg() if not odd else bad(), bad(), bad(), rng.choice([0, 0, 0, 1]) if odd else 0)
    if roll < 0.86:
        return ins(rng.choice([4, 5, 6, 7, 26, 27, 30, 31, 80, 81, 82, 83]), reg(), reg(), reg() if rng.random() < 0.5 else 0)
    if roll < 0.88:
        return ins(1, reg())
    if roll < 0.90:
        return bytes(rng.randrange(256) for _ in range(8))
    # A short loop back, so that programs live long enough to run out of fuel.
    return ins(49, reg(), imm=rng.randrange(length))


def vector(rng):
    length = rng.randrange(1, 30)
    mem_size = rng.choice([0, 1, 2, 3, 4, 7, 8, 9, 16, 64])
    code = [instr(rng, length, mem_size) for _ in range(length)]
    # Registers pointing at the edges first, sometimes.
    if rng.random() < 0.5:
        pre = [ins(2, r, imm=rng.choice([length - 1, length, length + 1, mem_size - 1, mem_size - 8, mem_size]))
               for r in rng.sample(range(16), rng.randrange(1, 6))]
        code = pre + code
    fuel = rng.choice([0, 1, 2, 3, 5, 10, 50, 200, 1000, rng.randrange(1, 3000)])
    return (mem_size, fuel, rng.getrandbits(64), b"".join(code), rng.choice([0, 1]))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fast", required=True)
    ap.add_argument("--step", required=True)
    ap.add_argument("--count", type=int, default=50000)
    ap.add_argument("--seed", type=int, default=20261122)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    vectors = [vector(rng) for _ in range(args.count)]
    text = "\n".join(conformance.to_line(v) for v in vectors) + "\n"
    env = dict(os.environ, CML_HEAP_SIZE="64", CML_STACK_SIZE="64")
    want = subprocess.run([args.step], input=text, capture_output=True, text=True, env=env).stdout.splitlines()
    got = subprocess.run([args.fast], input=text, capture_output=True, text=True, env=env).stdout.splitlines()
    if len(want) != len(vectors) or len(got) != len(vectors):
        print(f"FAIL {len(got)} and {len(want)} lines for {len(vectors)} vectors")
        return 1
    endings = {}
    for i, (g, w) in enumerate(zip(got, want)):
        if g != w:
            print(f"FAIL vector {i}: {conformance.to_line(vectors[i])[:300]}\n  fast {g}\n  step {w}")
            return 1
        endings[w.split()[0]] = endings.get(w.split()[0], 0) + 1
    print(f"PASS vm_fast agrees with vm_step on {len(vectors)} programs; endings {dict(sorted(endings.items()))}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
