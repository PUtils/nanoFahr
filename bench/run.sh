#!/bin/bash
# Builds the benchmark with each compiler and runs it. Usage: bench/run.sh [RUNS]
set -euo pipefail
cd "$(dirname "$0")/.."
RUNS=${1:-3}
OUT=build/bench
CCOMP=${CCOMP:-ccomp}
CLANG=${CLANG:-clang}
PROGRAMS="sieve matmul fib hash"
VARIANTS="calls any calls+nofuel calls+nobounds calls+nofuel+nobounds"
mkdir -p "$OUT/nf" "$OUT/gen"
[ -x build/nfas ] || make tools >/dev/null

table="$OUT/gen/table.c"
{
    echo '#include "bench.h"'
    for p in $PROGRAMS; do
        for v in $VARIANTS; do
            echo "void aot_${p}_${v//+/_}(const nf_prog *p, nf_state *s);"
        done
    done
    echo 'const nf_aot nf_aots[] = {'
    for p in $PROGRAMS; do
        for v in $VARIANTS; do
            echo "    {\"$p\", \"$v\", aot_${p}_${v//+/_}},"
        done
    done
    echo '};'
    echo 'const uint64_t nf_aot_count = sizeof(nf_aots) / sizeof(nf_aots[0]);'
} > "$table"

GEN=""
for p in $PROGRAMS; do
    build/nfas "bench/programs/$p.nfahr" -o "$OUT/nf/$p.nfb"
    for v in $VARIANTS; do
        f="$OUT/gen/${p}_${v//+/_}.c"
        python3 bench/nf2c.py "$OUT/nf/$p.nfb" "$p" "$v" "$f"
        GEN="$GEN $f"
    done
done

SRC="bench/harness.c bench/native.c bench/tiers.c bench/plain.c src/nf_vm.c src/nf_sqrt.c src/nf_file.c $table $GEN"
$CCOMP -O -Isrc -Ibench -o "$OUT/bench_ccomp" $SRC
$CLANG -O2 -std=c99 -D_POSIX_C_SOURCE=200809L -Wno-everything -fno-strict-aliasing -Isrc -Ibench -o "$OUT/bench_clang" $SRC

TESTSRC="bench/diff.c bench/tiers.c bench/plain.c src/nf_vm.c src/nf_sqrt.c"
$CCOMP -O -Isrc -Ibench -o "$OUT/diff_ccomp" $TESTSRC
$CLANG -O1 -g -std=c99 -D_POSIX_C_SOURCE=200809L -Wno-everything -fno-strict-aliasing -fsanitize=address,undefined -fno-sanitize=alignment -fno-sanitize-recover=undefined,address -Isrc -Ibench -o "$OUT/diff_asan" $TESTSRC
"$OUT/diff_ccomp" 300000
"$OUT/diff_asan" 100000 2
python3 bench/diff_aot.py 200 "$OUT/aot_ccomp" "$CCOMP" -O
python3 bench/diff_aot.py 200 "$OUT/aot_clang" "$CLANG" -O2 -std=c99 -Wno-everything -fno-strict-aliasing

build/nfas bench/programs/soft_add.nfahr -o "$OUT/nf/soft_add.nfb"
build/nfas bench/programs/soft_mul.nfahr -o "$OUT/nf/soft_mul.nfb"
$CLANG -O2 -Isrc -o "$OUT/softfloat" bench/softfloat.c src/nf_vm.c src/nf_sqrt.c src/nf_file.c
"$OUT/softfloat" "$OUT/nf/soft_add.nfb" "$OUT/nf/soft_mul.nfb"

echo "=== CompCert"
"$OUT/bench_ccomp" "$OUT/nf" "$RUNS"
echo "=== clang -O2"
"$OUT/bench_clang" "$OUT/nf" "$RUNS"
