#!/usr/bin/env python3
"""Runs the Pancake VM on the conformance vectors and compares every final state with the reference's: the HOL4 machine in hol/ref,
which hol/ref/oracle.py checks against the retired Rocq machine's answers in tests/golden.py.

Left out, and counted: memory above the --max-mem limit, which the test buffer does not hold.

usage: compare.py --ref hol/ref/nf_ref --vm hol/vm/test/vmtest
"""
import argparse
import os
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tests"))
import conformance  # noqa: E402


def covered(v, max_mem):
    return v[0] <= max_mem


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", required=True)
    ap.add_argument("--vm", required=True)
    ap.add_argument("--max-mem", type=int, default=4 << 20)
    ap.add_argument("--heap", default="64")
    args = ap.parse_args()
    dirs, rand, loops = conformance.generate(3000, 300, 20261102)
    vectors = dirs + rand + loops
    kept = [v for v in vectors if covered(v, args.max_mem)]
    lines = [conformance.to_line(v) for v in kept]
    text = "\n".join(lines) + "\n"
    want = subprocess.run([args.ref], input=text, capture_output=True, text=True)
    if want.returncode != 0 or len(want.stdout.splitlines()) != len(lines):
        print(f"FAIL the reference exited {want.returncode} with {len(want.stdout.splitlines())} lines for {len(lines)}\n{want.stderr[:1000]}")
        return 1
    got = subprocess.run([args.vm], input=text, capture_output=True, text=True,
                         env=dict(os.environ, CML_HEAP_SIZE=args.heap, CML_STACK_SIZE="64"))
    w, g = want.stdout.splitlines(), got.stdout.splitlines()
    bad = [i for i in range(len(w)) if i >= len(g) or g[i] != w[i]]
    endings = {}
    for l in w:
        endings[l.split()[0]] = endings.get(l.split()[0], 0) + 1
    print(f"{len(kept)} vectors compared, {len(vectors) - len(kept)} left out; endings {dict(sorted(endings.items()))}")
    if bad or got.returncode != 0:
        print(f"FAIL {len(bad)} differ, exit {got.returncode}, {len(g)} lines for {len(w)} {got.stderr[:200]}")
        for i in bad[:5]:
            print(f"  vector {i}: {lines[i][:160]}\n    VM   {g[i] if i < len(g) else '(none)'}\n    ref  {w[i]}")
        return 1
    print("PASS the Pancake VM agrees with the reference on every vector")
    return 0


if __name__ == "__main__":
    sys.exit(main())
