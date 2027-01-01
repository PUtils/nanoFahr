#!/bin/sh
# emit.sh COV OUTDIR FILE.nfb...: for each file, writes OUTDIR/NAME.bin, the bytes of x64_bytes T x64_vloc (K COV) for its program, with guarded loops,
# evaluated in the logic; with VLOC set to a HOL term such as "vloc_by fib_order", for those places instead of x64_vloc's.
# Run from this directory, after Holmake (through hol-one where that is the rule).
HOL=${HOL:-$(dirname "$(command -v Holmake)")/hol}
C=$1; D=$2; shift 2
{ echo 'val _ = load "x64EmitLib";'
  for f in "$@"; do n=$(basename "$f" .nfb); echo "val _ = x64EmitLib.emit_with (Parse.Term [QUOTE \"${VLOC:-x64_vloc}\"]) $C (\"$f\", \"$D/$n.bin\");"; done; } | "$HOL" --maxheap 4000M --noconfig --holstate="$(dirname "$HOL")/../examples/l3-machine-code/x64/step/x64-heap"
