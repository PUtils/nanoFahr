#!/usr/bin/env bash
# Runs the bridge in rounds: certificates/bridge.py lists the goals, certificates/bridge.sml proves what it can under HOL4's
# logging kernel, and its article is kept as DIR/round-N.art. Each round proves what the one before it cited,
# until a round has no goals or proves none.
#
# usage: bridge.sh SPEC DIR      HOLOTDIR is a HOL4 built with --otknl. HOL_RUN, if set, is a command HOL runs under
# (such as a lock that keeps one HOL job on the machine).
set -eo pipefail
: "${HOLOTDIR:?set HOLOTDIR to a HOL4 built with --otknl}"
spec=$1 dir=$2
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$dir"
for _ in 1 2 3 4 5 6 7 8; do
  python3 "$here/bridge.py" "$spec" "$HOLOTDIR/src/opentheory/hol4.int" "$dir" | tee "$dir/goals.txt"
  grep -q ' 0 goals' "$dir/goals.txt" && break
  n=$(( $(ls "$dir" | grep -c "^round-[0-9]*\.art$" || true) + 1 ))
  cp "$here/bridge-proofs.sml" "$here/bridge-reals.sml" "$dir/"
  rm -f "$dir/round.raw.art"   # one a stopped round left would be taken for this round's
  (cd "$dir" && $HOL_RUN sh -c 'exec "$0" --maxheap "$1" < "$2"' "$HOLOTDIR/bin/hol" "${HOL_MAXHEAP:-7000M}" "$here/bridge.sml" > "round-$n.log" 2>&1)
  tail -1 "$dir/round-$n.log"
  grep -q '^0 of ' "$dir/round-$n.log" && { rm -f "$dir/round.raw.art"; break; }
  # Kept raw, as HOL4 writes it: the articles it bridges to are raw too, numeral markers and all (chain.py defines them).
  mv "$dir/round.raw.art" "$dir/round-$n.art"
done
grep -h 'NOT PROVED' "$dir"/round-*.log | sort -u || true
