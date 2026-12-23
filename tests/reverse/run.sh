#!/bin/sh
# Tests build/nfas's reverse{} encryption: it encrypts and tags the regions a program marks, as the version-2
# format and the cipher conventions say. Needs only the assembler, not the VM. From the repository root: tests/reverse/run.sh
set -e
B=build/nfas
[ -x "$B" ] || { echo "build $B first: make tools"; exit 1; }
python3 tests/reverse/check.py --nfas "$B"
