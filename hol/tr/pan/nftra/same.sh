#!/bin/sh
# same.sh NFRUN BIN FILE.nfb [RUN...]: runs BIN, the code nftra.sh -l linked for FILE, against NFRUN, nfrun's own binary, on FILE: the
# same output, message and exit status at every fuel from 0 to 300, at fuels across the whole run, and when the file is refused, as
# hol/tr/pan/compiled/run.sh does for the benchmarks. RUN, if given, runs BIN: arch -x86_64 for x64 code on Apple Silicon, for example.
set -e
[ $# -ge 3 ] || { echo "usage: same.sh NFRUN BIN FILE.nfb [RUN...]" >&2; exit 2; }
R=$1; X=$2; F=$3; shift 3
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
n=0
same() {
  a=0; "$R" "$@" "$F" > "$T/a" 2>&1 || a=$?
  b=0; ${RUN} "$X" "$@" "$F" > "$T/b" 2>&1 || b=$?
  [ $a = $b ] && cmp -s "$T/a" "$T/b" || { echo "FAIL $X $*: nfrun $a $(cat "$T/a"), translated $b $(cat "$T/b")"; exit 1; }
  n=$((n + 1))
}
RUN="$*"
i=0; while [ $i -le 300 ]; do same --fuel $i; i=$((i + 1)); done
for f in 65535 262149 262150 1000003 7654321 50000017 123456789; do same --fuel $f; done
same
same --max-mem 65535
same --max-io 0
echo "PASS $(basename "$X"): the translation and nfrun agree on $n runs of $(basename "$F")"
