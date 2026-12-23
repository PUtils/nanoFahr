#!/usr/bin/env bash
# Writes an OpenTheory article for every theory of a directory of hol/: each script rerun under HOL4's logging kernel, in a copy
# of the directory under ../build/certificates/hol, so that nothing it builds mixes with the ordinary build. Each article holds
# every primitive step of its theory's proofs, and names as assumptions the theorems it takes from other theories.
#
#   articles.sh                     the theories of hol/ (all but checks), in ../build/certificates/hol.
#   articles.sh '' machine theorems  only those theories of hol/ (a64_run_correct's ancestry needs no reals or floats).
#   articles.sh tr                  the theories of hol/tr (ntl, ntlMerge), in ../build/certificates/hol/tr.
#   articles.sh tr/a64              the theories of hol/tr/a64, in ../build/certificates/hol/tr/a64.
#   articles.sh vm                  the theories of hol/vm, which need CakeML's Pancake theories (CAKEMLOTDIR).
#
# The first argument is the subdirectory of hol/ (empty for hol/ itself); any further arguments name the theories to log,
# defaulting to all of the directory's but checks. A subdirectory's theories assume their ancestors', so run articles.sh for
# hol/ first, then each ancestor directory before the one that uses it: the copy mirrors hol/'s layout, so a Holmakefile's
# `..`/`../..` finds the ancestors already logged alongside.
#
# HOLOTDIR is a HOL4 built with bin/build --otknl, at the same commit as HOLDIR, with otknl-eval.patch applied; OPENTHEORY the
# directory holding the opentheory tool, which that build calls. For hol/vm, CAKEMLOTDIR is a copy of CakeML, at the commit
# CAKEMLDIR is at, built by that HOL4 (its misc heap and the Pancake theories hol/vm uses). One Holmake job, as other HOL builds
# may be running.
set -eo pipefail
: "${HOLOTDIR:?set HOLOTDIR to a HOL4 built with --otknl}"
sub=${1:-}
shift || true
src=hol${sub:+/$sub}
out=build/certificates/hol${sub:+/$sub}
cd "$(dirname "$0")/.."
[ -d "$src" ] || { echo "no such directory: $src" >&2; exit 1; }
mkdir -p "$out"
# The whole directory, its libraries and the Pancake sources its scripts read included; not what the ordinary build made.
rsync -a --exclude .hol --exclude '*Theory.*' --exclude '*.uo' --exclude '*.ui' "$src"/ "$out"/
certificates/unfinished.sh "$out"
rm -rf "$out/.hol/make-deps"   # an earlier copy's dependency analysis can miss a library copied since
if [ "$#" -gt 0 ]; then theories="$*"
else theories=$(cd "$src" && ls *Script.sml | sed 's/Script\.sml$//' | grep -v '^checks$'); fi
{ printf '\n# Written by certificates/articles.sh: the article of each theory.\narticles:'
  for t in $theories; do printf ' %s.art' "$t"; done
  printf '\n.PHONY: articles\n'; } >> "$out/Holmakefile"
export PATH="${OPENTHEORY:+$OPENTHEORY:}$PATH"
# hol/vm's parse runs untraced: a theorem it makes must not claim a proof.
"$HOLOTDIR/bin/hol" --maxheap 2000 < certificates/untraced-check.sml | grep '^untraced-check: untraced theorems claim no proof$'
if [ "$sub" = vm ]; then
  : "${CAKEMLOTDIR:?set CAKEMLOTDIR to a copy of CakeML built with HOLOTDIR}"
  mkdir -p build/certificates/hol/gpu   # in hol/vm's INCLUDES; none of its theories uses one of hol/gpu's
  cd "$out" && HOLDIR="$HOLOTDIR" CAKEMLDIR="$CAKEMLOTDIR" "$HOLOTDIR/bin/Holmake" ${HOLMAKE_FLAGS:--j1} --no_prereqs articles
else
  cd "$out" && HOLDIR="$HOLOTDIR" "$HOLOTDIR/bin/Holmake" ${HOLMAKE_FLAGS:--j1} articles
fi
ls -la *.art
