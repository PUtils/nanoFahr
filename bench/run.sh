#!/bin/sh
# Times the HOL4 runtime on bench/programs, best of RUNS: vm.pnk's vm_run (nf_run_slow), fast.pnk's prepared interpreter (nf_run), and the
# same workloads in C. Times are this thread's CPU time on a performance core, so other work on the machine moves them less than
# wall-clock time; the rest of the machine still matters, so note what else runs. From the repository root:
#   CAKE=path/to/cake-arm8-64 bench/run.sh [RUNS]
set -e
: "${CAKE:?set CAKE to the directory holding cake}"
RUNS=${1:-3}
B=build/bench
mkdir -p $B
cc -O2 -std=c11 -Itools -o build/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
for p in sieve matmul fib hash; do build/nfas bench/programs/$p.nfahr -o $B/$p.nfb; done
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk > $B/api.pnk
"$CAKE/cake" --pancake --target=arm8 --main_return=true < $B/api.pnk > $B/api.S
SRC="bench/bench.c bench/native.c hol/vm/rt/nf_vm.c tools/nf_file.c"
cc -O2 -std=c11 -DSLOW -Ihol/vm/rt -Itools -o $B/bench_run $SRC $B/api.S
cc -O2 -std=c11 -Ihol/vm/rt -Itools -o $B/bench_fast $SRC $B/api.S
uptime
echo "=== vm_run"
$B/bench_run $B "$RUNS"
echo "=== vm_prep and vm_fast"
$B/bench_fast $B "$RUNS"
