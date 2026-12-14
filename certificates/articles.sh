#!/usr/bin/env bash
# Writes an OpenTheory article for every theory of a directory of hol/: each script rerun under HOL4's logging kernel, in a copy
# of the directory under ../build/certificates/hol, so that nothing it builds mixes with the ordinary build. Each article holds
# every primitive step of its theory's proofs, and names as assumptions the theorems it takes from other theories.
#
#   articles.sh                     the theories of hol/ (all but checks), in ../build/certificates/hol.
#   articles.sh '' machine theorems  only those theories of hol/ (a64_run_correct's ancestry needs no reals or floats).
#   articles.sh tr                  the theories of hol/tr (ntl, ntlMerge), in ../build/certificates/hol/tr.
#   articles.sh tr/a64              the theories of hol/tr/a64, in ../build/certificates/hol/tr/a64.
#
# The first argument is the subdirectory of hol/ (empty for hol/ itself); any further arguments name the theories to log,
# defaulting to all of the directory's but checks. A subdirectory's theories assume their ancestors', so run articles.sh for
# hol/ first, then each ancestor directory before the one that uses it: the copy mirrors hol/'s layout, so a Holmakefile's
# `..`/`../..` finds the ancestors already logged alongside.
#
# HOLOTDIR is a HOL4 built with bin/build --otknl, at the same commit as HOLDIR; OPENTHEORY the directory holding the opentheory
# tool, which that build calls. One Holmake job, as other HOL builds may be running.
set -eo pipefail
: "${HOLOTDIR:?set HOLOTDIR to a HOL4 built with --otknl}"
cd "$(dirname "$0")/.."
sub=${1:-}
shift || true
src=hol${sub:+/$sub}
out=build/certificates/hol${sub:+/$sub}
[ -d "$src" ] || { echo "no such directory: $src" >&2; exit 1; }
mkdir -p "$out"
cp "$src"/*Script.sml "$src"/Holmakefile "$out"/
if [ "$#" -gt 0 ]; then theories="$*"
else theories=$(cd "$src" && ls *Script.sml | sed 's/Script\.sml$//' | grep -v '^checks$'); fi
{ printf '\n# Written by certificates/articles.sh: the article of each theory.\narticles:'
  for t in $theories; do printf ' %s.art' "$t"; done
  printf '\n.PHONY: articles\n'; } >> "$out/Holmakefile"
export PATH="${OPENTHEORY:+$OPENTHEORY:}$PATH"
cd "$out" && HOLDIR="$HOLOTDIR" "$HOLOTDIR/bin/Holmake" -j1 articles
ls -la *.art
