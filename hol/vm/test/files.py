#!/usr/bin/env python3
"""Runs the Pancake runner, nfrun.pnk's main with the VM, on whole files, and compares what it hands @done with what the reference
gives on the same file: fileScript.sml and the machine in hol/ref, which hol/ref/oracle.py checks against the retired C loader's
answers in tests/golden.py.

The files: tests/file.py's, hostile and valid, whose code is mostly random bytes; and files built from the conformance programs of
tests/conformance.py, so the loaded program does real work, host calls and floats included, from memory the file's data fills.
Each line is "fuel max_code max_mem max_io max_caps allow_modules allow_hex file_hex".

usage: files.py --ref hol/ref/file_ref --vm hol/vm/test/nfruntest [--count N] [--batch]

With --batch the runner is given every line at once, and answers one line each, as web/test/files.mjs does.
"""
import argparse
import os
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tests"))
import conformance  # noqa: E402
import file as filevec  # noqa: E402

FUEL = 2000


def from_program(rng, v):
    """A file running conformance vector v's code, with its capabilities requested and data filling part of its memory."""
    mem_size, fuel, mask, code = v[:4]
    caps = [i for i in range(64) if (mask >> i) & 1]
    data = rng.randbytes(rng.randrange(min(mem_size, 64) + 1))
    f = filevec.build(len(code) // 8, mem_size, rng.choice([0, 8, 32, 64]), caps, code, data,
                      modules=conformance.modules_of(v))
    allow = bytes(1 if i in caps or rng.randrange(4) == 0 else 0 for i in range(max(caps, default=-1) + 1 + rng.randrange(3)))
    if caps and rng.randrange(10) == 0:
        allow = bytes(0 if i == rng.choice(caps) else b for i, b in enumerate(allow))
    lim = (4096, 1 << 20, 4096, 64, 3)
    return min(fuel, 100000), lim, allow, f


def line(fuel, lim, allow, f):
    return f"{fuel} " + " ".join(map(str, lim)) + f" {allow.hex() or '-'} {f.hex() or '-'}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", required=True)
    ap.add_argument("--vm", required=True)
    ap.add_argument("--count", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=20261117)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--batch", action="store_true")
    # The HOL file spec (fileScript.sml) is version 1. The C loader of web/ is a superset: it also reads version-2 files, the
    # reverse{} regions section (tools/nf_file.c), which the spec does not model yet, so the two part ways on a file that declares a
    # version the spec does not know. Pass --max-file-version 1 for such an implementation, to compare only inside the spec's domain.
    ap.add_argument("--max-file-version", type=int, default=None)
    args = ap.parse_args()
    rng = random.Random(args.seed)

    vectors = [(FUEL, lim, rng.choice([b"", b"\1" * 40]), f) for lim, f in filevec.directed()]
    for _ in range(args.count):
        f = filevec.valid(rng)
        for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
            f = filevec.mutate(rng, f)
        vectors.append((FUEL, filevec.LIMITS, filevec.allow_table(rng, f), f))
    dirs, rand, loops = conformance.generate(3000, 300, 20261102)
    fits = lambda v: v[0] <= 1 << 20 and len(v[3]) // 8 <= 4096
    progs = [v for v in dirs + rand + loops if fits(v)]
    vectors += [from_program(rng, v) for v in rng.sample(progs, min(args.count, len(progs)))]
    # Programs that use sel (opcode 40), so the loader and VM meet it on a whole file too, not only in the directed vectors.
    sels = [v for v in conformance.sel_vectors() if fits(v)]
    vectors += [from_program(rng, v) for v in rng.sample(sels, min(args.count, len(sels)))]
    if args.max_file_version is not None:
        def within_spec(v):
            f = v[3]
            return len(f) < 8 or int.from_bytes(f[4:8], "little") <= args.max_file_version
        vectors = [v for v in vectors if within_spec(v)]
    lines = [line(*v) for v in vectors]

    # A reference older than sel traps on opcode 40, in the sel files above too. compare.py probes for that and stops with a clear
    # message, and the run scripts run it before this; a bare difference here on the sel files points the same way.
    want = subprocess.run([args.ref], input="\n".join(lines) + "\n", capture_output=True, text=True).stdout.splitlines()
    if len(want) != len(lines):
        print(f"FAIL the reference answered {len(want)} of {len(lines)}")
        return 1
    env = dict(os.environ)

    def one(l):
        r = subprocess.run([args.vm], input=l + "\n", capture_output=True, text=True, env=env)
        return r.stdout.strip() if r.returncode == 0 else f"exit {r.returncode} {r.stderr[:100]}"

    if args.batch:
        r = subprocess.run([args.vm], input="\n".join(lines) + "\n", capture_output=True, text=True, env=env)
        got = [l.strip() for l in r.stdout.splitlines()] if r.returncode == 0 else []
        got += [f"exit {r.returncode} {r.stderr[:100]}"] * (len(lines) - len(got))
    else:
        with ThreadPoolExecutor(args.jobs) as ex:
            got = list(ex.map(one, lines))
    bad = [i for i in range(len(lines)) if got[i] != want[i]]
    kinds = {}
    for w in want:
        k = w.split()[0] + ":" + w.split()[1]
        kinds[k] = kinds.get(k, 0) + 1
    print(f"{len(lines)} files; outcomes (kind:code) {dict(sorted(kinds.items()))}")
    if bad:
        print(f"FAIL {len(bad)} differ")
        for i in bad[:5]:
            print(f"  file {i}: {lines[i][:200]}\n    runner {got[i]}\n    ref    {want[i]}")
        return 1
    print("PASS the Pancake runner agrees with the reference on every file")
    return 0


if __name__ == "__main__":
    sys.exit(main())
