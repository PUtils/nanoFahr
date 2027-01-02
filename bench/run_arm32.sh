#!/bin/sh
# Builds backend B's 32-bit ARM code for bench/a64's programs with nftr-arm32 (hol/tr/arm32/nftr/compiled), and checks it against the
# VM (nf_run_slow) at every fuel from 0 to 59, on an ARMv6K and an ARMv7-A CPU in Unicorn (bench/arm32/check.c). Needs Unicorn
# (brew install unicorn) and an Arm64 cake. From the repository root:
#   CAKE=path/to/cake-arm8-64 NFTR=hol/tr/arm32/nftr/compiled/nftr-arm32 bench/run_arm32.sh
set -e
: "${CAKE:?set CAKE to the directory holding cake}"
: "${NFTR:?set NFTR to the nftr-arm32 program}"
UC=${UNICORN:-$(brew --prefix unicorn 2>/dev/null || echo /usr/local)}
B=build/bench/arm32
mkdir -p $B
cc -O2 -std=c11 -Itools -o build/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk > $B/api.pnk
"$CAKE/cake" --pancake --target=arm8 --main_return=true < $B/api.pnk > $B/api.S
for t in mem div jrbad jrmid end loop host sel; do
  build/nfas bench/a64/$t.nfahr -o $B/t_$t.nfb
  "$NFTR" arm32_t_$t < $B/t_$t.nfb > $B/t_$t.S
done
cc -O2 -std=c11 -Ihol/vm/rt -Itools -I"$UC/include" -o $B/check_arm32 bench/arm32/check.c hol/vm/rt/nf_vm.c tools/nf_file.c $B/api.S \
  -L"$UC/lib" -lunicorn
$B/check_arm32 $B
