#!/usr/bin/env python3
"""The HOL4 reference as the tests' oracle, checked against the retired one's recorded answers.

Runs nfhol_ref, the machine of machineScript.sml and the loader of fileScript.sml translated to CakeML (refProgScript.sml), in the
mode the retired oracle's flags name. Then, as a cross-check, asks tests/golden.py for the retired Rocq or C oracle's answer to the same
input: if there is one and it differs, this fails. An input golden.py never recorded, from a new or changed test, is answered by the
HOL4 reference alone, with a note on stderr.

  nf_ref            the conformance line format      nfhol_ref
  nf_ref --sys      tests/system.py                  nfhol_ref --sys
  nf_ref --file     tests/file.py                    nfhol_ref --file
  file_ref          hol/vm/test/files.py             nfhol_ref --load

usage: oracle.py --as nf_ref|file_ref [flags]; hol/ref/nf_ref and hol/ref/file_ref call it. NFHOL_REF names the binary, by default
hol/ref/nfhol_ref_x64 (x86-64, run under Rosetta on Apple Silicon: see hol/README.md).
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
GOLDEN = os.path.join(HERE, "..", "..", "tests", "golden.py")
MODES = {("nf_ref", ()): [], ("nf_ref", ("--sys",)): ["--sys"], ("nf_ref", ("--file",)): ["--file"], ("file_ref", ()): ["--load"]}


def main():
    argv = sys.argv[1:]
    name = "nf_ref"
    if argv[:1] == ["--as"]:
        name, argv = argv[1], argv[2:]
    mode = MODES.get((name, tuple(argv)))
    if mode is None:
        sys.stderr.write(f"oracle.py: no HOL4 mode for {name} {' '.join(argv)}\n")
        return 2
    binary = os.environ.get("NFHOL_REF", os.path.join(HERE, "nfhol_ref_x64"))
    data = sys.stdin.buffer.read()
    hol = subprocess.run([binary, *mode], input=data, capture_output=True)
    if hol.returncode != 0:
        sys.stderr.buffer.write(hol.stderr)
        sys.stderr.write(f"oracle.py: {binary} {' '.join(mode)} exited {hol.returncode}\n")
        return 1
    gold = subprocess.run([sys.executable, GOLDEN, "--as", name, *argv], input=data, capture_output=True)
    if gold.returncode == 3:
        sys.stderr.write(f"oracle.py: golden.py has no answer for this input to {name} {' '.join(argv)}: the HOL4 reference alone\n")
    elif gold.returncode != 0:
        sys.stderr.buffer.write(gold.stderr)
        return 1
    elif gold.stdout != hol.stdout:
        h, g = hol.stdout.decode().splitlines(), gold.stdout.decode().splitlines()
        i = next((k for k in range(min(len(h), len(g))) if h[k] != g[k]), min(len(h), len(g)))
        sys.stderr.write(f"oracle.py: the HOL4 reference and golden.py differ for {name} {' '.join(argv)}: {len(h)} lines and {len(g)}, "
                         f"first at line {i}\n  HOL4   {h[i] if i < len(h) else '(none)'}\n  golden {g[i] if i < len(g) else '(none)'}\n")
        return 1
    sys.stdout.buffer.write(hol.stdout)
    return 0


if __name__ == "__main__":
    sys.exit(main())
