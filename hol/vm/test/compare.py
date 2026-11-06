#!/usr/bin/env python3
"""Runs the Pancake VM and the Rocq machine on the conformance vectors it covers so far, and compares every final state.

Left out, and counted: host calls (opcodes 64 and 65) and floats (96 and up), which the VM does not have yet, and memory above 4 MiB,
which the test buffer does not hold.

usage: compare.py --ref build/nf_ref --vm hol/vm/test/vmtest
"""
import argparse
import os
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tests"))
import conformance  # noqa: E402


def covered(v):
    mem_size, _, _, code = v[:4]
    ops = [code[i] for i in range(0, len(code), 8)]
    return mem_size <= 4 << 20 and not any(op in (64, 65) or op >= 96 for op in ops)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", required=True)
    ap.add_argument("--vm", required=True)
    args = ap.parse_args()
    dirs, rand, loops = conformance.generate(3000, 300, 20261102)
    vectors = dirs + rand + loops
    kept = [v for v in vectors if covered(v)]
    lines = [conformance.to_line(v) for v in kept]
    text = "\n".join(lines) + "\n"
    want = subprocess.run([args.ref], input=text, capture_output=True, text=True)
    got = subprocess.run([args.vm], input=text, capture_output=True, text=True,
                         env=dict(os.environ, CML_HEAP_SIZE="64", CML_STACK_SIZE="64"))
    w, g = want.stdout.splitlines(), got.stdout.splitlines()
    bad = [i for i in range(len(w)) if i >= len(g) or g[i] != w[i]]
    endings = {}
    for l in w:
        endings[l.split()[0]] = endings.get(l.split()[0], 0) + 1
    print(f"{len(kept)} vectors compared, {len(vectors) - len(kept)} left out; endings {dict(sorted(endings.items()))}")
    if bad or got.returncode != 0:
        print(f"FAIL {len(bad)} differ, exit {got.returncode}, {len(g)} lines for {len(w)} {got.stderr[:200]}")
        for i in bad[:5]:
            print(f"  vector {i}: {lines[i][:160]}\n    VM   {g[i] if i < len(g) else '(none)'}\n    Rocq {w[i]}")
        return 1
    print("PASS the Pancake VM agrees with the Rocq machine on every vector")
    return 0


if __name__ == "__main__":
    sys.exit(main())
