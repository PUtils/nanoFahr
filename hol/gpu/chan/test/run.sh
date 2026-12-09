#!/bin/sh
# Builds the channel with FahrGPU's interpreter and loader using cake, and compares it with the definition on random sessions. From
# the repository root: CAKE=path/to/cake-arm8-64 hol/gpu/chan/test/run.sh
set -e
: "${CAKE:?set CAKE to the directory holding cake and basis_ffi.c}"
T=hol/gpu/chan/test
I=hol/gpu/interp
cat $T/harness.pnk hol/gpu/chan/chan.pnk $I/gpu.pnk $I/gpuops.pnk $I/gpuload.pnk > $T/all.pnk
"$CAKE/cake" --pancake --target=arm8 < $T/all.pnk > $T/chan.S
cc -O2 -o $T/chantest $T/chan.S $T/harness_ffi.c "$CAKE/basis_ffi.c" -lm
for s in 1 2 3; do python3 -I $T/checkchan.py --vm $T/chantest --count 400 --seed $s; done
