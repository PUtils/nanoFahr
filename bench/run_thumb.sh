#!/bin/sh
# Builds backend T's Thumb code for bench/a64's programs with nftr-thumb (hol/tr/thumb/nftr/compiled), and checks it against the VM
# (nf_run_slow) at every fuel from 0 to 59, on a Cortex-M0 (ARMv6-M) in Unicorn (bench/thumb/check.c). Needs Unicorn
# (brew install unicorn) and an Arm64 cake. nftr-thumb is built by Holmake nftr-thumb in hol/tr/thumb/nftr/compiled, or from the
# nftr-thumb.S that Holmake writes there: cc -O2 -o nftr-thumb nftr-thumb.S $CAKEMLDIR/basis/basis_ffi.c -lm. From the repository root:
#   CAKE=path/to/cake-arm8-64 NFTR=hol/tr/thumb/nftr/compiled/nftr-thumb bench/run_thumb.sh
set -e
: "${CAKE:?set CAKE to the directory holding cake}"
: "${NFTR:?set NFTR to the nftr-thumb program}"
UC=${UNICORN:-$(brew --prefix unicorn 2>/dev/null || echo /usr/local)}
B=build/bench/thumb
mkdir -p $B
cc -O2 -std=c11 -Itools -o build/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk > $B/api.pnk
"$CAKE/cake" --pancake --target=arm8 --main_return=true < $B/api.pnk > $B/api.S
for t in mem div jrbad jrmid end loop host sel; do
  build/nfas bench/a64/$t.nfahr -o $B/t_$t.nfb
  "$NFTR" < $B/t_$t.nfb > $B/t_$t.bin
done
cc -O2 -std=c11 -Ihol/vm/rt -Itools -I"$UC/include" -o $B/check_thumb bench/thumb/check.c hol/vm/rt/nf_vm.c tools/nf_file.c $B/api.S \
  -L"$UC/lib" -lunicorn
$B/check_thumb $B
