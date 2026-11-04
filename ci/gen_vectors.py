#!/usr/bin/env python3
"""Writes the inputs for ci/run-target.sh, and what the specification answers to each.

The targets need no Rocq and no oracle of their own: every answer here comes from the
specification, extracted and run on this machine.

usage: gen_vectors.py REF NFAS OUT
"""

import os
import random
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tests"))
import conformance as c  # noqa: E402
import file as f  # noqa: E402
import system as s  # noqa: E402

# A 32-bit target cannot hold these, so they go in a separate list.
SPARSE_ABOVE = 1 << 24


def write(out, name, lines, ref, args):
    text = "\n".join(lines) + "\n"
    with open(os.path.join(out, name + ".in"), "w") as h:
        h.write(text)
    done = subprocess.run([ref, *args], input=text, capture_output=True, text=True, check=True)
    with open(os.path.join(out, name + ".want"), "w") as h:
        h.write(done.stdout)
    return len(lines)


def main():
    ref, nfas, out = sys.argv[1:4]
    os.makedirs(out, exist_ok=True)
    dirs, rand, loops = c.generate(3000, 300, 20261102)
    vectors = dirs + rand + loops
    n_all = write(out, "vm", [c.to_line(v) for v in vectors], ref, [])
    n_small = write(out, "vm32", [c.to_line(v) for v in vectors if v[0] <= SPARSE_ABOVE], ref, [])

    rng = random.Random(20261103)
    systems = []
    for _ in range(400):
        n = rng.randrange(1, 5)
        insts = [c.loop_vector(rng) if rng.random() < 0.4 else c.random_vector(rng) for _ in range(n)]
        systems.append(s.to_line(s.schedule(rng, n, rng.randrange(1, 400)), insts))
    write(out, "sys", systems, ref, ["--sys"])

    rng = random.Random(20261103)
    files = [f.line(lim, rng.choice([b"", b"\1" * 40]), body) for lim, body in f.directed()]
    for _ in range(3000):
        body = f.valid(rng)
        for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
            body = f.mutate(rng, body)
        files.append(f.line(f.LIMITS, f.allow_table(rng, body), body))
    write(out, "file", files, ref, ["--file"])

    for name in ["hello", "sieve"]:
        subprocess.run([nfas, os.path.join(ROOT, "examples", name + ".nfahr"), "-o", os.path.join(out, name + ".nfb")], check=True)
    print(f"vectors: {n_all} ({n_small} for 32-bit targets), {len(systems)} systems, {len(files)} files")


if __name__ == "__main__":
    main()
