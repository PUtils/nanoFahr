#!/bin/sh
# Runs backend W's modules for the four benchmarks under node against nfrun: wasm_module, evaluated in HOL, for each file, called
# with nf.step from wstep.c, at every fuel from 0 to 300, at seven large ones, at the default, and with too little memory allowed;
# the exit status and the output must be nfrun's. From the repository root:
#   hol/tr/wasm/test/emit.sh
# Needs wasmEmitTheory built (Holmake in hol/tr/wasm), node, a clang with the WebAssembly target (WASM_CC, emscripten's by default),
# and hol/vm/compiled/nfrun_compiled.S (NFRUN_S), the proved runner for arm64. HOL runs through HOL_RUN, hol-one.sh by default.
set -e
here=$(cd "$(dirname "$0")" && pwd)
w=$(cd "$here/.." && pwd)
out=${OUT:-build/wasm-emit}
mkdir -p "$out"
out=$(cd "$out" && pwd)
WASM_CC=${WASM_CC:-$(em-config LLVM_ROOT)/clang}
NFRUN_S=${NFRUN_S:-hol/vm/compiled/nfrun_compiled.S}
HOL=${HOL:-$HOME/CLionProjects/proof-tools/pinned/HOL/bin/hol}
RUN=${HOL_RUN:-$HOME/CLionProjects/proof-tools/hol-one.sh}
PROGS="sieve matmul fib hash"

cc -O2 -std=c11 -Itools -o "$out/nfas" tools/nfas.c tools/nf_file.c tools/nf_crypto.c
cc -O2 -std=c11 -o "$out/nfrun" "$NFRUN_S" hol/vm/rt/nfrt.c
"$WASM_CC" --target=wasm32 -std=c11 -O2 -ffp-contract=off -ffreestanding -nostdlib -Wall -Wextra -Werror -Iweb -Itools \
  -Wl,--no-entry -Wl,--export-memory -Wl,--strip-all -o "$out/wstep.wasm" "$here/wstep.c" web/nf_vm.c web/nf_sqrt.c tools/nf_file.c
for p in $PROGS; do "$out/nfas" bench/programs/$p.nfahr -o "$out/$p.nfb"; done

sed -e "s|@W@|$w|g" -e "s|@OUT@|$out|g" -e "s|@PROGS@|$PROGS|g" "$here/emit_hol.sml" > "$out/emit_hol.sml"
(cd "$out" && $RUN "$HOL" --maxheap 4000M < emit_hol.sml) > "$out/hol.log" 2>&1
grep 'bytes in' "$out/hol.log" || { echo "FAIL: HOL wrote no module (see $out/hol.log)"; exit 1; }

{ i=0; while [ $i -le 300 ]; do echo "--fuel $i"; i=$((i + 1)); done
  for f in 65535 262149 262150 1000003 7654321 50000017 123456789; do echo "--fuel $f"; done
  echo ""; echo "--max-mem 65535"; } > "$out/runs"
cd "$out"
fail=0
for p in $PROGS; do
  n=0
  while IFS= read -r args; do
    s1=0; ./nfrun $args $p.nfb > exp 2>&1 || s1=$?
    s2=0; node "$here/emit_run.mjs" wstep.wasm $p.wasm $args $p.nfb > got 2>&1 || s2=$?
    if [ "$s1" != "$s2" ] || ! cmp -s exp got; then
      echo "FAIL $p $args: nfrun $s1 $(cat exp), module $s2 $(cat got)"; fail=1; break
    fi
    n=$((n + 1))
  done < runs
  [ $fail = 0 ] && echo "PASS $p: backend W's module and nfrun agree on $n runs"
done
exit $fail
