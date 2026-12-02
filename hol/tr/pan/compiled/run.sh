#!/bin/sh
# Runs sieve's translation, the machine code sieve_compiled_correct is about, against nfrun, the code nfrun_compiled_correct is about: the
# same output, message and exit status at every fuel from 0 to 300, at fuels across the whole run, and when the file is refused. Then the
# time of a whole run of each. From the repository root, after hol/vm/compiled and hol/tr/pan/compiled are built.
set -e
D=hol/tr/pan/compiled
B=build/tr
mkdir -p $B
cc -O2 -std=c11 -Itools -o $B/nfas tools/nfas.c tools/nf_file.c
cc -O2 -std=c11 -o $B/nfrun hol/vm/compiled/nfrun_compiled.S hol/vm/rt/nfrt.c
cc -O2 -std=c11 -o $B/sieve $D/sieve_compiled.S hol/vm/rt/nfrt.c
$B/nfas bench/programs/sieve.nfahr -o $B/sieve.nfb
cmp $B/sieve.nfb $D/sieve.nfb || { echo "FAIL sieve: trSieveCompile's bytes are not what nfas gives"; exit 1; }
n=0
same() {
  a=0; $B/nfrun "$@" $B/sieve.nfb > $B/a.out 2>&1 || a=$?
  b=0; $B/sieve "$@" $B/sieve.nfb > $B/b.out 2>&1 || b=$?
  [ $a = $b ] && cmp -s $B/a.out $B/b.out || { echo "FAIL sieve $*: nfrun $a $(cat $B/a.out), translated $b $(cat $B/b.out)"; exit 1; }
  n=$((n + 1))
}
i=0; while [ $i -le 300 ]; do same --fuel $i; i=$((i + 1)); done
for f in 65535 262149 262150 1000003 7654321 50000017 123456789; do same --fuel $f; done
same
same --max-mem 65535
same --max-io 0
echo "PASS sieve: the translated file and nfrun agree on $n runs"
for p in nfrun sieve; do
  for k in 1 2 3 4 5; do /usr/bin/time -p $B/$p $B/sieve.nfb 2>&1 | awk '/^user/{print $2}'; done | sort -n | head -1 | sed "s/^/best of 5, user seconds, $p: /"
done
