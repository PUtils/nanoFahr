#!/usr/bin/env bash
# Writes an OpenTheory article for every theory of hol/, or of hol/vm: each script rerun under HOL4's logging kernel, in a copy
# in ../build/certificates/hol, so that nothing it builds mixes with the ordinary build. Each article holds every primitive step
# of its theory's proofs, and names as assumptions the theorems it takes from other theories.
#
# usage: articles.sh [hol | hol/vm]      hol/vm after hol, which its theories build on
#
# HOLOTDIR is a HOL4 built with bin/build --otknl, at the same commit as HOLDIR, with otknl-eval.patch applied; OPENTHEORY the
# directory holding the opentheory tool, which that build calls. For hol/vm, CAKEMLOTDIR is a copy of CakeML, at the commit
# CAKEMLDIR is at, built by that HOL4 (its misc heap and the Pancake theories hol/vm uses). One Holmake job, as other HOL builds
# may be running.
set -eo pipefail
: "${HOLOTDIR:?set HOLOTDIR to a HOL4 built with --otknl}"
dir=${1:-hol}
cd "$(dirname "$0")/.."
out=build/certificates/$dir
mkdir -p "$out"
# The whole directory, its libraries and the Pancake sources its scripts read included; not what the ordinary build made.
rsync -a --exclude .hol --exclude '*Theory.*' --exclude '*.uo' --exclude '*.ui' "$dir"/ "$out"/
certificates/unfinished.sh "$out"
rm -rf "$out/.hol/make-deps"   # an earlier copy's dependency analysis can miss a library copied since
theories=$(cd "$dir" && ls *Script.sml | sed 's/Script\.sml$//' | grep -v '^checks$')
{ printf '\n# Written by certificates/articles.sh: the article of each theory.\narticles:'
  for t in $theories; do printf ' %s.art' "$t"; done
  printf '\n.PHONY: articles\n'; } >> "$out/Holmakefile"
export PATH="${OPENTHEORY:+$OPENTHEORY:}$PATH"
# hol/vm's parse runs untraced: a theorem it makes must not claim a proof.
"$HOLOTDIR/bin/hol" --maxheap 2000 < certificates/untraced-check.sml | grep '^untraced-check: untraced theorems claim no proof$'
if [ "$dir" = hol/vm ]; then
  : "${CAKEMLOTDIR:?set CAKEMLOTDIR to a copy of CakeML built with HOLOTDIR}"
  mkdir -p build/certificates/hol/gpu   # in hol/vm's INCLUDES; none of its theories uses one of hol/gpu's
  cd "$out" && HOLDIR="$HOLOTDIR" CAKEMLDIR="$CAKEMLOTDIR" "$HOLOTDIR/bin/Holmake" ${HOLMAKE_FLAGS:--j1} --no_prereqs articles
else
  cd "$out" && HOLDIR="$HOLOTDIR" "$HOLOTDIR/bin/Holmake" ${HOLMAKE_FLAGS:--j1} articles
fi
ls -la *.art
