#!/bin/sh
# Builds FahrGPU's interpreter with cake and compares it with the definition on random and fixed kernels. From the repository root:
# CAKE=path/to/cake-arm8-64 hol/gpu/interp/test/run.sh
set -e
: "${CAKE:?set CAKE to the directory holding cake and basis_ffi.c}"
T=hol/gpu/interp/test
cat $T/harness.pnk hol/gpu/interp/gpu.pnk hol/gpu/interp/gpuops.pnk > $T/all.pnk
"$CAKE/cake" --pancake --target=arm8 < $T/all.pnk > $T/gpu.S
cc -O2 -o $T/gputest $T/gpu.S $T/harness_ffi.c "$CAKE/basis_ffi.c" -lm
for s in 1 2 3; do python3 -I $T/check.py --vm $T/gputest --count 5000 --seed $s; done
