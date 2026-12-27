#!/bin/sh
# Builds the threads runtime, build/threads/libnfthreads.a with hol/vm/rt/nf_threads.h, and its test harness: vm.pnk, float.pnk, vec.pnk, fast.pnk and threads_api.pnk compiled once by cake, then one copy
# per core with its symbols renamed vmN_, so each core has its own CakeML entry, stack and memory. From the repository root:
# CAKE=path/to/cake-arm8-64 hol/vm/test/threads_build.sh
set -e
: "${CAKE:?set CAKE to the directory holding cake and basis_ffi.c}"
B=build/threads
mkdir -p $B
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/fast.pnk hol/vm/threads_api.pnk > $B/thr_all.pnk
"$CAKE/cake" --pancake --target=arm8 --main_return=true < $B/thr_all.pnk > $B/nft_pk.S
objs=""
for n in 0 1 2 3 4 5 6 7; do
  sed -e "s/^# define cdecl(s) _##s\$/# define cdecl(s) _vm${n}_##s/" -e "s/^# define cdecl(s) s\$/# define cdecl(s) vm${n}_##s/" \
    $B/nft_pk.S > $B/nft_pk_$n.S
  grep -q "_vm${n}_##s" $B/nft_pk_$n.S || { echo "threads_build: the cdecl macro was not renamed"; exit 1; }
  cc -O2 -c -o $B/nft_pk_$n.o $B/nft_pk_$n.S
  objs="$objs $B/nft_pk_$n.o"
done
cc -O2 -std=c11 -Wall -Wextra -Ihol/vm/rt -c -o $B/nf_threads.o hol/vm/rt/nf_threads.c
rm -f $B/libnfthreads.a
ar rcs $B/libnfthreads.a $objs $B/nf_threads.o
cc -O2 -std=c11 -Wall -Wextra -Ihol/vm/rt -o $B/threads_harness hol/vm/test/threads_harness.c $B/libnfthreads.a -lpthread
echo "built $B/threads_harness"
