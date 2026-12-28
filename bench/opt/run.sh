#!/bin/sh
# Checks bench/ntl_a64.py's code with the optimisations OPT names (docs/design/optimizer.md) on the programs here, at every fuel
# from 0 to FUEL, against vm.pnk's vm_run. From the repository root, on an Apple Silicon Mac:
#   CAKE=path/to/cake-arm8-64 bench/opt/run.sh OPT [FUEL]
set -e
: "${CAKE:?set CAKE to the directory holding cake}"
B=build/bench/opt
mkdir -p $B
cc -O2 -std=c11 -Itools -o build/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk > $B/api.pnk
"$CAKE/cake" --pancake --target=arm8 --main_return=true < $B/api.pnk > $B/api.S
for t in oob copy hist search; do
  build/nfas bench/opt/$t.nfahr -o $B/$t.nfb
  NTL_A64_OPT="$1" python3 bench/ntl_a64.py $B/$t.nfb a64_o_$t > $B/$t.s
done
cc -O2 -std=c11 -Ihol/vm/rt -Itools -o $B/check_opt bench/opt/check.c hol/vm/rt/nf_vm.c tools/nf_file.c $B/api.S $B/*.s
$B/check_opt $B "${2:-4000}"
