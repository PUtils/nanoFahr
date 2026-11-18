#!/usr/bin/env python3
"""The retired Rocq and C oracles' answers, replayed.

Until 2026-11-18 the tests compared the HOL4 VM with the Rocq specification extracted to OCaml (build/nf_ref) and with the C loader
and VM (hol/vm/test/file_ref). Both were retired with the rest of the Rocq and C version, which the tag rocq-c-final keeps. Their
answers to the tests' inputs were recorded first, in tests/golden, and this program gives them back.

It stands where the oracle stood: give its path as --ref. The answer is looked up by the oracle's flags and its whole input, so an
input the oracle never saw has no answer: this program then says so and exits 3. That is what happens if a test's seed, count or
generator changes. Pass the oracle's own flags after --as: "golden.py --as file_ref" for the C one, nothing for the Rocq one.

To record, with the old oracle still built: GOLDEN_RECORD=path/to/oracle golden.py [--as NAME] [flags].
"""
import gzip
import hashlib
import os
import subprocess
import sys

STORE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "golden")


def main():
    argv = sys.argv[1:]
    name = "nf_ref"
    if argv[:1] == ["--as"]:
        name, argv = argv[1], argv[2:]
    data = sys.stdin.buffer.read()
    key = hashlib.sha256((name + "\0" + "\0".join(argv) + "\0").encode() + data).hexdigest()
    path = os.path.join(STORE, key[:16] + ".gz")
    real = os.environ.get("GOLDEN_RECORD")
    if real:
        done = subprocess.run([real, *argv], input=data, capture_output=True)
        if done.returncode != 0:
            sys.stderr.buffer.write(done.stderr)
            return done.returncode
        os.makedirs(STORE, exist_ok=True)
        with gzip.GzipFile(path, "wb", mtime=0) as f:
            f.write(done.stdout)
        sys.stdout.buffer.write(done.stdout)
        return 0
    if not os.path.exists(path):
        sys.stderr.write(f"golden.py: no recorded answer for this input to {name} {' '.join(argv)} ({key[:16]})\n")
        return 3
    with gzip.open(path, "rb") as f:
        sys.stdout.buffer.write(f.read())
    return 0


if __name__ == "__main__":
    sys.exit(main())
