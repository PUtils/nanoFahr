#!/bin/sh
# run.sh for x86-64: runs the four benchmarks' x64 translations, the machine code *_compiled_correct_x64 are about, against nfrun:
# the same output, message and exit status at every fuel from 0 to 300, at fuels across the whole run, and when the file is refused.
# On an x86-64 machine both are built for it; on Apple Silicon nfrun is native and the translations run under Rosetta. From the
# repository root, after hol/vm/compiled and hol/tr/pan/compiled are built.
set -e
D=hol/tr/pan/compiled
B=build/tr
mkdir -p $B
case "$(uname -m)" in
  x86_64) RUN= ;;
  arm64) RUN="arch -x86_64"; arch -x86_64 /usr/bin/true || { echo "FAIL: this arm64 machine cannot run x86-64 code (Rosetta)"; exit 1; } ;;
  *) echo "FAIL: no way to run x86-64 code on $(uname -m)"; exit 1 ;;
esac
cc -O2 -std=c11 -Itools -o $B/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
cc -O2 -std=c11 -o $B/nfrun hol/vm/compiled/nfrun_compiled.S hol/vm/rt/nfrt.c
same() {
  a=0; $B/nfrun "$@" $B/$p.nfb > $B/a.out 2>&1 || a=$?
  b=0; $RUN $B/${p}_x64 "$@" $B/$p.nfb > $B/b.out 2>&1 || b=$?
  [ $a = $b ] && cmp -s $B/a.out $B/b.out || { echo "FAIL $p $*: nfrun $a $(cat $B/a.out), translated $b $(cat $B/b.out)"; exit 1; }
  n=$((n + 1))
}
for p in sieve matmul fib hash; do
  cc -arch x86_64 -O2 -std=c11 -o $B/${p}_x64 $D/${p}_compiled_x64.S hol/vm/rt/nfrt.c
  $B/nfas bench/programs/$p.nfahr -o $B/$p.nfb
  cmp $B/$p.nfb $D/$p.nfb || { echo "FAIL $p: its compile theory's bytes are not what nfas gives"; exit 1; }
  n=0
  i=0; while [ $i -le 300 ]; do same --fuel $i; i=$((i + 1)); done
  for f in 65535 262149 262150 1000003 7654321 50000017 123456789; do same --fuel $f; done
  same
  same --max-mem 65535
  same --max-io 0
  echo "PASS $p: the x64 translation${RUN:+ (under Rosetta)} and nfrun agree on $n runs"
done
