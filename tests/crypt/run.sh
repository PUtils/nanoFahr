#!/bin/sh
# Tests build/nfcrypt, the crypt lowering pass: it rewrites frc's register-keyed crypt emit (cert
# trailing the body) to host CAP_FHE calls, and the result assembles under build/nfas. Needs the two
# tools, not the VM. From the repository root: tests/crypt/run.sh
set -e
C=build/nfcrypt
A=build/nfas
[ -x "$C" ] || { echo "build $C first: make tools"; exit 1; }
[ -x "$A" ] || { echo "build $A first: make tools"; exit 1; }
python3 tests/crypt/check.py --nfcrypt "$C" --nfas "$A"
