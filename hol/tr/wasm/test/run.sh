#!/bin/sh
# Compares wasmCore with node's WebAssembly engine on random modules of its subset.
#   run.sh [SEED [COUNT]]    needs wat2wasm, node, and wasmCoreTheory built (Holmake in ..), and HOL through HOL_RUN
#   (default: hol-one.sh with the pinned HOL), which is given this script's input.
set -e
here=$(cd "$(dirname "$0")" && pwd)
seed=${1:-1}
count=${2:-200}
out=${OUT:-$(mktemp -d)}
python3 -I "$here/gen.py" "$seed" "$count" "$out"
for i in $(seq 0 $((count - 1))); do wat2wasm "$out/t$i.wat" -o "$out/t$i.wasm"; done
node "$here/run.mjs" "$out" > "$out/node.txt"
HOL=${HOL:-$HOME/CLionProjects/proof-tools/pinned/HOL/bin/hol}
RUN=${HOL_RUN:-$HOME/CLionProjects/proof-tools/hol-one.sh}
w=$(cd "$here/.." && pwd)
sed '1,4s|^load "wasmCoreTheory";|val _ = loadPath := "'"$w"'" :: "'"$w"'/.hol/objs" :: !loadPath; load "wasmCoreTheory";|' \
  "$here/run_hol.sml" > "$out/run_hol.sml"
(cd "$out" && $RUN "$HOL" --maxheap 4000M < run_hol.sml) > "$out/hol.log" 2>&1
grep -E '^[0-9]+ (val|trap|other|error)' "$out/hol.log" > "$out/hol.txt" || true
n=$(wc -l < "$out/node.txt")
h=$(wc -l < "$out/hol.txt")
if [ "$n" -ne "$count" ] || [ "$h" -ne "$count" ]; then echo "incomplete: node $n, hol $h of $count (see $out)"; exit 2; fi
if diff "$out/node.txt" "$out/hol.txt" > "$out/diff.txt"; then
  echo "$count modules, seed $seed: node and wasmCore agree on every result, trap and memory byte compared"
  echo "traps: $(grep -c ' trap ' "$out/node.txt")"
else
  echo "differ: $(grep -c '^<' "$out/diff.txt") (see $out/diff.txt)"; exit 1
fi
