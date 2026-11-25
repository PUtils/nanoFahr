#!/usr/bin/env bash
# Writes an OpenTheory article for every theory of hol/: each script rerun under HOL4's logging kernel, in a copy of hol/ in
# ../build/certificates/hol, so that nothing it builds mixes with the ordinary build. Each article holds every primitive step of
# its theory's proofs, and names as assumptions the theorems it takes from other theories.
#
# HOLOTDIR is a HOL4 built with bin/build --otknl, at the same commit as HOLDIR; OPENTHEORY the directory holding the opentheory
# tool, which that build calls. One Holmake job, as other HOL builds may be running.
set -eo pipefail
: "${HOLOTDIR:?set HOLOTDIR to a HOL4 built with --otknl}"
cd "$(dirname "$0")/.."
out=build/certificates/hol
mkdir -p "$out"
cp hol/*Script.sml hol/Holmakefile "$out"/
theories=$(cd hol && ls *Script.sml | sed 's/Script\.sml$//' | grep -v '^checks$')
{ printf '\n# Written by certificates/articles.sh: the article of each theory.\narticles:'
  for t in $theories; do printf ' %s.art' "$t"; done
  printf '\n.PHONY: articles\n'; } >> "$out/Holmakefile"
export PATH="${OPENTHEORY:+$OPENTHEORY:}$PATH"
cd "$out" && HOLDIR="$HOLOTDIR" "$HOLOTDIR/bin/Holmake" -j1 articles
ls -la *.art
