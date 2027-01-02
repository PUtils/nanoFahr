#!/bin/sh
# Checks bench/ntl_proto.py against vm_run on the programs here, at every fuel from 0 to 59. From the repository root:
#   CAKE=path/to/cake-arm8-64 bench/check/run.sh
set -e
: "${CAKE:?set CAKE to the directory holding cake}"
B=build/check
mkdir -p $B
cc -O2 -std=c11 -Itools -o build/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk > $B/all.pnk
for p in mem div jrbad jrmid end loop; do
  build/nfas bench/check/$p.nfahr -o $B/$p.nfb
  python3 bench/ntl_proto.py $B/$p.nfb $p >> $B/all.pnk
done
"$CAKE/cake" --pancake --target=arm8 --main_return=true < $B/all.pnk > $B/all.S
cc -O2 -std=c11 -Ihol/vm/rt -Itools -o $B/check_proto bench/check/check.c hol/vm/rt/nf_vm.c tools/nf_file.c $B/all.S
$B/check_proto $B
