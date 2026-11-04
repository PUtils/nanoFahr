#!/bin/bash
# Counts what the programs here execute. Usage: bench/needs/run.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
OUT=build/needs
mkdir -p "$OUT"
clang -O1 -std=c99 -Wno-everything -Isrc -o "$OUT/count" bench/needs/count.c src/nf_vm.c src/nf_sqrt.c
for f in bench/needs/*.nfahr; do
    n=$(basename "$f" .nfahr)
    build/nfas "$f" -o "$OUT/$n.nfb"
    "$OUT/count" "$OUT/$n.nfb"
done
