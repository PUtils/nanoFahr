#!/usr/bin/env python3
"""Runs the Pancake VM on the conformance vectors and compares every final state with the reference's: the HOL4 machine in hol/ref,
which hol/ref/oracle.py checks against the retired Rocq machine's answers in tests/golden.py. The sel vectors, which the retired
machine never ran, go in a batch of their own, answered by the HOL4 machine alone.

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
    # Two batches: generate's, whose every answer the reference cross-checks against the retired oracle's, and sel's, which that
    # oracle never knew and the reference answers alone.
    ok = batch("conformance", dirs + rand + loops, args)
    if not conformance.oracle_knows_sel(args.ref):
        print(f"FAIL sel: the reference {args.ref} rejects opcode 40, so it predates sel; rebuild it "
              f"(hol/vm/test/run.sh writes build/hol/nfhol_ref_x64) before comparing sel")
        return 1
    return 0 if batch("sel", conformance.sel_vectors(), args) and ok else 1


def batch(name, vectors, args):
    kept = [v for v in vectors if covered(v, args.max_mem)]
    lines = [conformance.to_line(v) for v in kept]
    text = "\n".join(lines) + "\n"
    want = subprocess.run([args.ref], input=text, capture_output=True, text=True)
    if want.returncode != 0 or len(want.stdout.splitlines()) != len(lines):
        print(f"FAIL {name}: the reference exited {want.returncode} with {len(want.stdout.splitlines())} lines for {len(lines)}\n"
              f"{want.stderr[:1000]}")
        return False
    got = subprocess.run([args.vm], input=text, capture_output=True, text=True,
                         env=dict(os.environ, CML_HEAP_SIZE=args.heap, CML_STACK_SIZE="64"))
    w, g = want.stdout.splitlines(), got.stdout.splitlines()
    bad = [i for i in range(len(w)) if i >= len(g) or g[i] != w[i]]
    endings = {}
    for l in w:
        endings[l.split()[0]] = endings.get(l.split()[0], 0) + 1
    print(f"{name}: {len(kept)} vectors compared, {len(vectors) - len(kept)} left out; endings {dict(sorted(endings.items()))}")
    if bad or got.returncode != 0:
        print(f"FAIL {name}: {len(bad)} differ, exit {got.returncode}, {len(g)} lines for {len(w)} {got.stderr[:200]}")
        for i in bad[:5]:
            print(f"  vector {i}: {lines[i][:160]}\n    VM   {g[i] if i < len(g) else '(none)'}\n    ref  {w[i]}")
        return False
    print(f"PASS {name}: the VM agrees with the reference on every vector")
    return True

if __name__ == "__main__":
    sys.exit(main())
