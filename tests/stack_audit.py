#!/usr/bin/env python3
"""Fails if CompCert's assembly for our C accesses memory through a misaligned sp.

CompCert splits a frame that has outgoing stack arguments into two adjustments. Above
512 bytes it stores through sp between them, while sp may not be 16-byte aligned, and
Apple Silicon faults on that with EXC_BAD_ACCESS. CompCert's semantics do not model
sp alignment, so its proof does not exclude this. A pre-indexed store checks sp before
moving it, which is why small frames survive.

The first check is on a program known to fault, so this cannot pass by no longer
recognising the pattern.

usage: stack_audit.py FILE.c [FILE.c ...]
"""

import os
import re
import subprocess
import sys
import tempfile

SUB_SP = re.compile(r"^\s*sub\s+sp, sp, #(\d+)")
ADD_SP = re.compile(r"^\s*add\s+sp, sp, #(\d+)")
PRE_INDEX = re.compile(r"\[sp, #-(\d+)\]!")
SP_ACCESS = re.compile(r"\[sp[,\]]")
LABEL = re.compile(r"^_?[A-Za-z_][\w$]*:")

KNOWN_BAD = """
#include <stdio.h>
int main(void) { char buf[760]; buf[0] = 1; printf("%d\\n", (int)buf[0]); return 0; }
"""


def violations(asm):
    """Returns the lines that access memory through sp while it is misaligned."""
    found = []
    offset = 0
    for line in asm.splitlines():
        if LABEL.match(line):
            offset = 0
            continue
        pre = PRE_INDEX.search(line)
        if pre:
            if offset % 16 != 0:
                found.append(line.strip())
            offset += int(pre.group(1))
            continue
        sub = SUB_SP.match(line)
        if sub:
            offset += int(sub.group(1))
            continue
        add = ADD_SP.match(line)
        if add:
            offset -= int(add.group(1))
            continue
        if SP_ACCESS.search(line) and offset % 16 != 0:
            found.append(line.strip())
    return found


def assemble(path, ccomp, tmp):
    out = os.path.join(tmp, "out.s")
    subprocess.run([ccomp, "-O", "-Isrc", "-Itests", "-S", "-o", out, path], check=True,
                   capture_output=True, text=True)
    with open(out) as f:
        return f.read()


def main():
    ccomp = os.environ.get("CCOMP", "ccomp")
    files = sys.argv[1:]
    if not files:
        print("FAIL stack audit: no files given")
        return 1
    with tempfile.TemporaryDirectory() as tmp:
        bad = os.path.join(tmp, "known_bad.c")
        with open(bad, "w") as f:
            f.write(KNOWN_BAD)
        if not violations(assemble(bad, ccomp, tmp)):
            print("FAIL stack audit: did not flag a program known to fault")
            return 1
        ok = True
        for path in files:
            found = violations(assemble(path, ccomp, tmp))
            if found:
                print(f"FAIL stack audit: {path}: {found[:3]}")
                ok = False
    if ok:
        print(f"PASS stack audit: {len(files)} files, sp aligned at every access, known-bad program flagged")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
