#!/bin/sh
# Builds backend RV32's code with nftr-rv32 (hol/tr/rv32/nftr/compiled) for the programs of bench/rv32 and for bench/a64's sel, and
# checks it against the VM (nf_run_slow) at every fuel from 0 to 59, on a generic RV32 and a SiFive E31 CPU in Unicorn
# (bench/rv32/check.c). The other programs of bench/a64 use division, the checked operations or host calls, and
# bench/rv32/end.nfahr falls through past its last instruction: nftr-rv32 refuses all of these, and the script checks that it
# does. Needs Unicorn (brew install unicorn) and an Arm64 cake. From the repository root:
#   CAKE=path/to/cake-arm8-64 NFTR=hol/tr/rv32/nftr/compiled/nftr-rv32 bench/run_rv32.sh
set -e
: "${CAKE:?set CAKE to the directory holding cake}"
: "${NFTR:?set NFTR to the nftr-rv32 program}"
UC=${UNICORN:-$(brew --prefix unicorn 2>/dev/null || echo /usr/local)}
B=build/bench/rv32
mkdir -p $B
cc -O2 -std=c11 -Itools -o build/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk > $B/api.pnk
"$CAKE/cake" --pancake --target=arm8 --main_return=true < $B/api.pnk > $B/api.S
# nftr-rv32 refuses a memory under 8 bytes, and sel.nfahr asks for none: it gets 8.
{ echo '.mem 8'; cat bench/a64/sel.nfahr; } > $B/sel.nfahr
for t in alu mem ctrl jrbad fcmp ftoi sel; do
  if [ $t = sel ]; then src=$B/sel.nfahr; else src=bench/rv32/$t.nfahr; fi
  build/nfas $src -o $B/t_$t.nfb
  "$NFTR" rv32_t_$t < $B/t_$t.nfb > $B/t_$t.S
  if grep -q '^#error' $B/t_$t.S; then echo "$src: refused by nftr-rv32"; exit 1; fi
done
for t in mem div jrbad jrmid end loop host; do
  build/nfas bench/a64/$t.nfahr -o $B/a64_$t.nfb
  "$NFTR" rv32_a64_$t < $B/a64_$t.nfb > $B/a64_$t.S 2> $B/a64_$t.err
  if ! grep -q '^#error' $B/a64_$t.S || ! grep -q 'does not take yet' $B/a64_$t.err; then
    echo "bench/a64/$t.nfahr: not refused for its instructions"; exit 1
  fi
done
echo "bench/a64's mem div jrbad jrmid end loop host: refused, as expected (an instruction the backend does not take yet)"
# bench/rv32/end.nfahr's last instruction falls through past the code, which ok_ins does not take either.
build/nfas bench/rv32/end.nfahr -o $B/t_end.nfb
"$NFTR" rv32_t_end < $B/t_end.nfb > $B/t_end.S 2> $B/t_end.err
if ! grep -q '^#error' $B/t_end.S; then echo "bench/rv32/end.nfahr: translated, but expected to be refused"; exit 1; fi
echo "bench/rv32/end.nfahr: refused, as expected (its last instruction falls through)"
cc -O2 -std=c11 -Ihol/vm/rt -Itools -I"$UC/include" -o $B/check_rv32 bench/rv32/check.c hol/vm/rt/nf_vm.c tools/nf_file.c $B/api.S \
  -L"$UC/lib" -lunicorn
$B/check_rv32 $B alu mem ctrl jrbad fcmp ftoi sel
