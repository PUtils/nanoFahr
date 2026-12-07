#!/bin/sh
# emit.sh OUTDIR FILE.nfb...: for each file, writes OUTDIR/NAME.bin, the bytes of ia32_image for its program, evaluated in the logic.
# Run from this directory, after Holmake (through hol-one where that is the rule).
HOL=${HOL:-$(dirname "$(command -v Holmake)")/hol}
D=$1; shift
{ echo 'val _ = load "ia32EmitLib";'
  for f in "$@"; do n=$(basename "$f" .nfb); echo "val _ = ia32EmitLib.emit (\"$f\", \"$D/$n.bin\");"; done; } | "$HOL" --noconfig
