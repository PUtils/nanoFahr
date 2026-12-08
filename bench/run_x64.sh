#!/bin/sh
# Builds backend B's x86-64 code for bench/a64's programs and bench/programs' workloads, as hol/tr/x64/emit evaluates it in the
# logic, and checks the first against the VM (nf_run_slow) at every fuel from 0 to 59. On Apple Silicon the x86-64 build runs under
# Rosetta 2. fib is also emitted with places chosen for it (vloc_by fib_order). On an x86-64 machine it also times the workloads (bench/x64/linux.sh does both on x86-64 Linux, from the files this
# writes to build/bench/x64). From the repository root, after Holmake in hol/tr/x64/emit (through hol-one where that is the rule):
#   CAKE=path/to/cake bench/run_x64.sh [COV]
set -e
: "${CAKE:?set CAKE to the directory holding cake}"
COV=${1:-32}
B=build/bench/x64
mkdir -p $B
case "$(uname -m)" in
  x86_64) RUN= ;;
  arm64) RUN="arch -x86_64"; arch -x86_64 /usr/bin/true || { echo "FAIL: this arm64 machine cannot run x86-64 code (Rosetta)"; exit 1; } ;;
  *) echo "FAIL: no way to run x86-64 code on $(uname -m)"; exit 1 ;;
esac
case "$(uname -s)" in Darwin) ARCH="-arch x86_64" ;; *) ARCH= ;; esac
cc -O2 -std=c11 -Itools -o build/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk > $B/api.pnk
"$CAKE/cake" --pancake --target=x64 --main_return=true < $B/api.pnk > $B/api.S
T="mem div jrbad jrmid end loop host lguard"
W="sieve matmul fib hash"
for t in $T; do build/nfas bench/a64/$t.nfahr -o $B/t_$t.nfb; done
for w in $W; do build/nfas bench/programs/$w.nfahr -o $B/$w.nfb; done
R=$(pwd)
(cd hol/tr/x64/emit && ./emit.sh "$COV" "$R/$B" $(for t in $T; do echo "$R/$B/t_$t.nfb"; done) $(for w in $W; do echo "$R/$B/$w.nfb"; done)) \
  > $B/emit.log
cp $B/fib.nfb $B/fibp.nfb
(cd hol/tr/x64/emit && VLOC="vloc_by fib_order" ./emit.sh "$COV" "$R/$B" "$R/$B/fibp.nfb") > $B/emit_fibp.log
for n in $(for t in $T; do echo t_$t; done) $W fibp; do
  { echo '#if defined(__APPLE__)'; echo "#define NAME _x64_$n"; echo '#else'; echo "#define NAME x64_$n"; echo '#endif'
    echo '  .text'; echo '  .globl NAME'; echo '  .p2align 4'; echo 'NAME:'
    od -An -v -tu1 $B/$n.bin | awk '{ if (NF) { printf "  .byte"; for (i = 1; i <= NF; i++) printf "%s%s", (i > 1 ? "," : " "), $i; printf "\n" } }'
  } > $B/x64_$n.S
done
cc $ARCH -O2 -std=c11 -Ihol/vm/rt -Itools -o $B/check_x64 bench/x64/check.c hol/vm/rt/nf_vm.c tools/nf_file.c $B/api.S \
  $(for t in $T; do echo $B/x64_t_$t.S; done)
$RUN $B/check_x64 $B
if [ -z "$RUN" ]; then
  cc -O2 -std=c11 -Ihol/vm/rt -Itools -o $B/bench_x64 bench/x64/bench_x64.c bench/native.c hol/vm/rt/nf_vm.c tools/nf_file.c \
    $B/api.S $(for w in $W fibp; do echo $B/x64_$w.S; done)
  uptime
  $B/bench_x64 $B 5
fi
