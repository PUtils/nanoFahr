#!/bin/bash
# The measurements behind docs/design/instructions.md. Needs the nanofahr-ci image for the
# other targets and the nanofahr-vst switch for the proof. Under qemu a float result comes
# from qemu's software float, not a real CPU. Usage: bench/floats/run.sh
set -euo pipefail
cd "$(dirname "$0")"
HERE=$PWD
OUT=$HERE/../../build/bench/floats
mkdir -p "$OUT/proof" "$OUT/oracle"
CCOMP=${CCOMP:-ccomp}

docker run --rm --network none -v "$HERE:/p:ro" nanofahr-ci sh /p/targets.sh

for f in probe probe2; do
    "$CCOMP" -O -o "$OUT/$f" "$f.c"
    echo "=== macOS CompCert $f"
    "$OUT/$f"
    clang -O2 -ffp-contract=off -o "$OUT/$f.cl" "$f.c"
    echo "=== macOS clang $f"
    "$OUT/$f.cl"
    clang -arch x86_64 -O2 -ffp-contract=off -o "$OUT/$f.x86" "$f.c"
    echo "=== Rosetta x86_64 clang $f"
    arch -x86_64 "$OUT/$f.x86"
done
clang -O1 -ffp-contract=off -o "$OUT/sf" sf.c -lm
"$OUT/sf"
python3 -I rational_growth.py
python3 -I rational_limbs.py

cd "$OUT/oracle"
cp "$HERE"/oracle/* .
rocq compile X.v >/dev/null 2>&1
"$CCOMP" -O -o gen gen.c
ocamlfind ocamlopt -w -a x.mli x.ml main.ml -o orc >/dev/null
./gen | ./orc

cd "$OUT/proof"
cp "$HERE"/proof/* .
clightgen -normalize -o fadd.v fadd.c
rocq compile -Q . "" fadd.v >/dev/null 2>&1
rocq compile -Q . "" verif_fadd.v 2>&1 | grep -A20 Axioms
