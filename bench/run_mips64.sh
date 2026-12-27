#!/bin/sh
# Builds backend B's MIPS64 code for bench/a64's programs with nftr-mips64 (hol/tr/mips64/nftr/compiled), and checks it against the
# VM (nf_run_slow) at every fuel from 0 to 59, big-endian on a 5Kc and a MIPS64R2-generic CPU in Unicorn (bench/mips64/check.c).
# A generated program, long, takes the fallback for code too long for the branches. Each .S is also put through a MIPS64
# assembler, when one is found, to check that it assembles. Needs Unicorn (brew install unicorn) and an Arm64 cake. From the repository root:
#   CAKE=path/to/cake-arm8-64 NFTR=hol/tr/mips64/nftr/compiled/nftr-mips64 bench/run_mips64.sh
# MIPS_CC names the assembler (default: clang with a mips64 target if it has one, else zig cc).
set -e
: "${CAKE:?set CAKE to the directory holding cake}"
: "${NFTR:?set NFTR to the nftr-mips64 program}"
UC=${UNICORN:-$(brew --prefix unicorn 2>/dev/null || echo /usr/local)}
B=build/bench/mips64
mkdir -p $B
if [ -z "$MIPS_CC" ]; then
  if echo 'nop' | clang -target mips64-linux-gnuabi64 -x assembler -c - -o /dev/null 2>/dev/null; then
    MIPS_CC="clang -target mips64-linux-gnuabi64"
  elif command -v zig >/dev/null; then
    MIPS_CC="zig cc -target mips64-linux-gnuabi64"
  fi
fi
cc -O2 -std=c11 -Itools -o build/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk > $B/api.pnk
"$CAKE/cake" --pancake --target=arm8 --main_return=true < $B/api.pnk > $B/api.S
# long: too long for the blocks' branches, so nftr-mips64 writes only the shared code and every step is handed over.
{ printf '.mem 8\n.code\n        li r1, 0\n        li r2, 3\n'
  i=0; while [ $i -lt 1600 ]; do printf '        add r1, r1, r2\n'; i=$((i + 1)); done
  printf '        halt r1\n'; } > $B/long.nfahr
for t in mem div jrbad jrmid end loop host sel long; do
  if [ $t = long ]; then src=$B/long.nfahr; else src=bench/a64/$t.nfahr; fi
  build/nfas $src -o $B/t_$t.nfb
  "$NFTR" mips64_t_$t < $B/t_$t.nfb > $B/t_$t.S
  if [ -n "$MIPS_CC" ]; then $MIPS_CC -c $B/t_$t.S -o $B/t_$t.o; fi
done
if [ -n "$MIPS_CC" ]; then echo "assembled with $MIPS_CC"; else echo "no MIPS64 assembler found: not assembled"; fi
cc -O2 -std=c11 -Ihol/vm/rt -Itools -I"$UC/include" -o $B/check_mips64 bench/mips64/check.c hol/vm/rt/nf_vm.c tools/nf_file.c $B/api.S \
  -L"$UC/lib" -lunicorn
$B/check_mips64 $B
