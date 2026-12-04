#!/usr/bin/env bash
# Writes the certificate and checks it: the library's articles, hol/'s, the bridges between them, all of it as one stream, and the
# reader's report of it, which must rest on HOL's three axioms and nothing else. Steps already done are only checked to be.
#
# usage: certify.sh [check]      with check, only the stream and the reader, from articles and bridges already written
#
# HOLOTDIR, CAKEMLOTDIR, OPENTHEORY and OPENTHEORY_DATA (OpenTheory's theories) as for articles.sh and bridge.sh, HOL_RUN as there.
# CML_HEAP_SIZE is the reader's heap in MB. The reader is certificates/reader/reader, built by Holmake there with the ordinary HOL4.
set -eo pipefail
: "${HOLOTDIR:?set HOLOTDIR to a HOL4 built with --otknl}"
: "${CAKEMLOTDIR:?set CAKEMLOTDIR to a copy of CakeML built with HOLOTDIR}"
: "${OPENTHEORY_DATA:?set OPENTHEORY_DATA to the directory of the OpenTheory theories}"
export HOLOTDIR CAKEMLOTDIR OPENTHEORY_DATA
cd "$(dirname "$0")/.."
out=build/certificates reader=certificates/reader/reader
[ -x $reader ] || { echo "no $reader: run Holmake in certificates/reader" >&2; exit 1; }
if [ "$1" != check ]; then
  certificates/library.sh
  $HOL_RUN certificates/articles.sh hol
  for n in "" 2 3 4 5 6 7; do certificates/bridge.sh certificates/hol.spec $out/bridge$n; done
  for n in 8 9 10 11; do certificates/bridge.sh certificates/pancake.spec $out/bridge$n; done
fi
python3 certificates/chain.py certificates/pancake.spec > $out/pancake.stream
CML_HEAP_SIZE=${CML_HEAP_SIZE:-5000} $HOL_RUN $reader $out/pancake.stream > $out/pancake.report
# The reader says OK! once every line has checked; an axiom it was not given a proof of is in its context.
axioms=$(grep -c '^NewAxiom' $out/pancake.report || true)
if [ "$(head -1 $out/pancake.report)" = 'OK!' ] && [ "$axioms" = 3 ]; then
  echo "certified: $(grep -c '^|-' $out/pancake.report) theorems, from HOL's three axioms ($out/pancake.report)"
else
  echo "NOT certified: $(head -1 $out/pancake.report), $axioms axioms" >&2; exit 1
fi
