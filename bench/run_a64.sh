#!/bin/sh
# Builds bench/ntl_a64.py's Arm64 code for bench/programs and bench/a64, checks it against the VM, and times it against vm_fast and C,
# best of RUNS, on an Apple Silicon Mac. From the repository root:
#   CAKE=path/to/cake-arm8-64 bench/run_a64.sh [RUNS]
set -e
: "${CAKE:?set CAKE to the directory holding cake}"
RUNS=${1:-3}
B=build/bench
mkdir -p $B/a64
cc -O2 -std=c11 -Itools -o build/nfas tools/nfas.c tools/nf_file.c
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk > $B/api.pnk
"$CAKE/cake" --pancake --target=arm8 --main_return=true < $B/api.pnk > $B/api.S
for p in sieve matmul fib hash; do
  build/nfas bench/programs/$p.nfahr -o $B/$p.nfb
  python3 bench/ntl_a64.py $B/$p.nfb a64_$p > $B/a64_$p.s
done
for t in mem div jrbad jrmid end loop; do
  build/nfas bench/a64/$t.nfahr -o $B/a64/$t.nfb
  python3 bench/ntl_a64.py $B/a64/$t.nfb a64_t_$t > $B/a64/$t.s
done
RT="hol/vm/rt/nf_vm.c tools/nf_file.c $B/api.S"
cc -O2 -std=c11 -Ihol/vm/rt -Itools -o $B/check_a64 bench/a64/check.c $RT $B/a64/*.s
cc -O2 -std=c11 -Ihol/vm/rt -Itools -o $B/bench_a64 bench/bench_a64.c bench/native.c $RT $B/a64_*.s
$B/check_a64 $B/a64
uptime
$B/bench_a64 $B "$RUNS"
