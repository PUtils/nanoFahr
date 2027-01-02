#!/bin/sh
# Builds Arm64 code for bench/programs and bench/a64, checks it against the VM, and times it against vm_fast and C, best of RUNS, on an
# Apple Silicon Mac. The code is nftr's if NFTR names that program (hol/tr/a64/nftr), else that of the prototype, bench/ntl_a64.py.
# From the repository root:
#   CAKE=path/to/cake-arm8-64 [NFTR=path/to/nftr] [NATIVE_O=-O3] bench/run_a64.sh [RUNS]
# NATIVE_O is the C compiler's optimisation level for the C baseline, -O2 unless given.
set -e
: "${CAKE:?set CAKE to the directory holding cake}"
RUNS=${1:-3}
B=build/bench
mkdir -p $B/a64
rm -f $B/a64_*.[sS] $B/a64/*.[sS]
if [ -n "$NFTR" ]; then D=-DNFTR; else D=; fi
emit() {  # FILE.nfb NAME OUT
  if [ -n "$NFTR" ]; then "$NFTR" "$2" < "$1" > "$3.S"; else python3 bench/ntl_a64.py "$1" "$2" > "$3.s"; fi
}
cc -O2 -std=c11 -Itools -o build/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk > $B/api.pnk
"$CAKE/cake" --pancake --target=arm8 --main_return=true < $B/api.pnk > $B/api.S
for p in sieve matmul fib hash copy hist sort; do
  build/nfas bench/programs/$p.nfahr -o $B/$p.nfb
  emit $B/$p.nfb a64_$p $B/a64_$p
done
for t in mem div jrbad jrmid end loop host sel; do
  build/nfas bench/a64/$t.nfahr -o $B/a64/$t.nfb
  emit $B/a64/$t.nfb a64_t_$t $B/a64/$t
done
RT="hol/vm/rt/nf_vm.c tools/nf_file.c $B/api.S"
cc -O2 -std=c11 $D -Ihol/vm/rt -Itools -o $B/check_a64 bench/a64/check.c $RT $B/a64/*.[sS]
cc ${NATIVE_O:--O2} -std=c11 -c -o $B/native.o bench/native.c
cc -O2 -std=c11 $D -Ihol/vm/rt -Itools -o $B/bench_a64 bench/bench_a64.c $B/native.o $RT $B/a64_*.[sS]
$B/check_a64 $B/a64
if [ -n "$NFTR" ]; then
  cc -O2 -std=c11 -Wall -Wextra -Ihol/vm/rt -Itools -o $B/run_native bench/a64/run_native.c $RT $B/a64/*.[sS]
  $B/run_native $B/a64
fi
uptime
$B/bench_a64 $B "$RUNS"
