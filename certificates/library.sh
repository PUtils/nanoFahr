#!/usr/bin/env bash
# Writes the articles of the library theories the certificate rests on: those of HOL4's and CakeML's the .txt lists here name, each
# built in its own directory by Holmake, as the targets otknl-articles.patch and cakeml-articles.patch add.
#
# usage: library.sh      HOLOTDIR, CAKEMLOTDIR and OPENTHEORY as for articles.sh. HOL_RUN, if set, is a command HOL runs under.
set -eo pipefail
: "${HOLOTDIR:?set HOLOTDIR to a HOL4 built with --otknl}"
: "${CAKEMLOTDIR:?set CAKEMLOTDIR to a copy of CakeML for HOLOTDIR}"
export HOLDIR=$HOLOTDIR CAKEMLDIR=$CAKEMLOTDIR PATH="${OPENTHEORY:+$OPENTHEORY:}$PATH"
cd "$(dirname "$0")"
here=$PWD
build() { "$here/unfinished.sh" "$1" && (cd "$1" && shift && echo "== $PWD: $*" && $HOL_RUN "$HOLOTDIR/bin/Holmake" ${HOLMAKE_FLAGS:--j1} "$@" < /dev/null); }
last= targets=
flush() { [ -z "$last" ] || build "$last" $targets; last= targets=; }
for list in hol-base hol-upper-a hol-upper-b hol-realax hol-real hol-ieee arm8-model arm8-step pancake-lib pancake-cakeml pancake-sem pancake-props; do
  # CakeML's theories start from a heap of their own.
  [ $list != pancake-cakeml ] || { flush; build "$CAKEMLOTDIR/misc" cakeml-heap; }
  while read -r line; do
    f=${line/\$HOLOTDIR/$HOLOTDIR}; f=${f/\$CAKEMLOTDIR/$CAKEMLOTDIR}
    [ "$(dirname "$f")" = "$last" ] || flush
    last=$(dirname "$f"); targets="$targets $(basename "$f")"
  done < $list.txt
done
flush
