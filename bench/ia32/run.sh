#!/bin/sh
# Writes the IA-32 backend's code for bench/a64's tests and bench/programs (hol/tr/ia32/emit), runs it in a qemu-system-i386 guest,
# and compares it with vm.pnk's run at fuel 0 to 59, and for bench/programs at enough fuel to finish (bench/ia32/run.c).
# Needs CAKE, the directory holding cake; HOL's bin on PATH; qemu-system-i386; and i686-w64-mingw32-gcc for the guest, which is
# freestanding, so any i686 gcc that writes PE or ELF objects would do with its own link step. From the repository root:
#   CAKE=path/to/cake-arm8-64 bench/ia32/run.sh
# With NFTR set to nftr-ia32 (hol/tr/ia32/nftr/compiled), the code comes from that program instead of from evaluation in the logic.
set -e
: "${CAKE:?set CAKE to the directory holding cake}"
R=$(pwd); B=$R/build/bench/ia32
mkdir -p $B/bin
cc -O2 -std=c11 -Itools -o $B/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
for t in mem div jrbad jrmid end loop host sel; do $B/nfas bench/a64/$t.nfahr -o $B/$t.nfb; done
for p in sieve matmul fib hash; do $B/nfas bench/programs/$p.nfahr -o $B/$p.nfb; done
if [ -n "$NFTR" ]; then
  for f in $B/*.nfb; do "$NFTR" < $f > $B/bin/$(basename $f .nfb).bin; test -s $B/bin/$(basename $f .nfb).bin; done
else
  (cd hol/tr/ia32/emit && Holmake && sh ./emit.sh $B/bin $B/*.nfb)
fi
G="i686-w64-mingw32"
$G-gcc -m32 -O2 -ffreestanding -fno-builtin -nostdlib -fno-asynchronous-unwind-tables -mgeneral-regs-only -c bench/ia32/guest.c -o $B/guest.o
$G-ld --image-base=0 -T bench/ia32/link.ld -o $B/guest.pe $B/guest.o
$G-objcopy -O binary -j .text -j .data $B/guest.pe $B/guest.bin
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk > $B/api.pnk
"$CAKE/cake" --pancake --target=arm8 --main_return=true < $B/api.pnk > $B/api.S
cc -O2 -std=c11 -Wall -Wextra -D_DARWIN_C_SOURCE -Ihol/vm/rt -Itools -o $B/run bench/ia32/run.c hol/vm/rt/nf_vm.c tools/nf_file.c $B/api.S
S=$(mktemp -d /tmp/nfia32.XXXXXX)  # a socket's path must be short
$B/run $B/guest.bin $B $B/bin $S/s mem div jrbad jrmid end loop host sel fib:1000000000 sieve:1000000000 hash:1000000000 \
  matmul:1000000000
rmdir $S
