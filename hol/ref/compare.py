#!/usr/bin/env python3
"""Runs the HOL4 machine on the conformance vectors and compares every final state with the retired Rocq machine's, as tests/golden.py
recorded them.

The vectors are tests/conformance.py's, with its seed. The runner's float arithmetic is the specification's own, but it has no conversion
between integers and floats or between f64 and f32, so vectors with opcode 105, 107 or 108 anywhere in their code are left out, and
counted.

usage: compare.py --ref tests/oracle/nf_ref --hol hol/ref/nfhol_ref [--count N] [--loops N] [--seed S]
"""
import argparse
import os
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "tests"))
import conformance  # noqa: E402


def has_float(code):
    return any(code[i] in (105, 107, 108) for i in range(0, len(code), 8))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", required=True)
    ap.add_argument("--hol", required=True)
    ap.add_argument("--count", type=int, default=3000)
    ap.add_argument("--loops", type=int, default=300)
    ap.add_argument("--seed", type=int, default=20261102)
    args = ap.parse_args()

    dirs, rand, loops = conformance.generate(args.count, args.loops, args.seed)
    vectors = dirs + rand + loops
    kept = [v for v in vectors if not has_float(v[3])]
    lines = [conformance.to_line(v) for v in kept]
    text = "\n".join(lines) + "\n"
    want = subprocess.run([args.ref], input=text, capture_output=True, text=True)
    got = subprocess.run([args.hol], input=text, capture_output=True, text=True)
    if want.returncode != 0 or got.returncode != 0:
        print(f"FAIL exit codes: Rocq {want.returncode}, HOL4 {got.returncode}\n{got.stderr[:2000]}")
        return 1
    w, g = want.stdout.splitlines(), got.stdout.splitlines()
    bad = [i for i in range(len(lines)) if i >= len(g) or g[i] != w[i]]
    endings = {}
    for l in w:
        endings[l.split()[0]] = endings.get(l.split()[0], 0) + 1
    print(f"{len(kept)} vectors compared, {len(vectors) - len(kept)} using a float conversion left out; endings {dict(sorted(endings.items()))}")
    if bad or len(g) != len(w):
        print(f"FAIL {len(bad)} differ, {len(g)} lines for {len(w)}")
        for i in bad[:5]:
            print(f"  vector {i}: {lines[i][:160]}\n    HOL4 {g[i] if i < len(g) else '(none)'}\n    Rocq {w[i]}")
        return 1
    print("PASS the HOL4 machine agrees with the Rocq one on every vector")
    return 0


if __name__ == "__main__":
    sys.exit(main())
