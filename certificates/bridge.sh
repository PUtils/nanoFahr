#!/usr/bin/env bash
# Runs the bridge in rounds: certificates/bridge.py lists the goals, certificates/bridge.sml proves what it can under HOL4's
# logging kernel, and opentheory compresses its article into DIR/round-N.art. Each round proves what the one before it cited,
# until a round has no goals or proves none.
#
# usage: bridge.sh SPEC DIR      HOLOTDIR is a HOL4 built with --otknl; OPENTHEORY the directory holding the opentheory tool.
set -eo pipefail
: "${HOLOTDIR:?set HOLOTDIR to a HOL4 built with --otknl}"
spec=$1 dir=$2
here=$(cd "$(dirname "$0")" && pwd)
ot="${OPENTHEORY:+$OPENTHEORY/}opentheory"
for _ in 1 2 3 4 5 6 7 8; do
  python3 "$here/bridge.py" "$spec" "$HOLOTDIR/src/opentheory/hol4.int" | tee "$dir/goals.txt"
  grep -q ' 0 goals' "$dir/goals.txt" && break
  n=$(( $(ls "$dir" | grep -c "^round-[0-9]*\.art$" || true) + 1 ))
  cp "$here/bridge-proofs.sml" "$dir/"
  (cd "$dir" && "$HOLOTDIR/bin/hol" < "$here/bridge.sml" > "round-$n.log" 2>&1)
  tail -1 "$dir/round-$n.log"
  grep -q '^0 of ' "$dir/round-$n.log" && { rm -f "$dir/round.raw.art"; break; }
  "$ot" info --article -o "$dir/round-$n.art" "$dir/round.raw.art" 2>&1 | grep -v '^WARNING' || true
  rm -f "$dir/round.raw.art"
done
grep -h 'NOT PROVED' "$dir"/round-*.log | sort -u || true
