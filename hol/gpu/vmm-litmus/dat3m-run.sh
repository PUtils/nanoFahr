#!/usr/bin/env bash
#
# Second, independent fidelity cross-check of the gpuVmm litmus verdicts: run
# them under the Dat3M/Dartagnan transcription of the Vulkan memory model
# (cat/vulkan.cat), an SMT-based engine separate from the Khronos Alloy model
# that run.sh uses.  This script runs NOTHING from inside a download directory:
# it takes a BUILT, pinned Dat3M checkout as input (see PROVENANCE for the
# pinned commit and how to obtain + build it), then:
#
#   1. runs each of our five gpuVmm executions (./dat3m-tests/*.litmus) under
#      vulkan.cat; every one is written so the model-correct answer is PASS, so
#      any non-PASS is a disagreement with the gpuVmm theorem;
#   2. replays Dat3M's own Vulkan litmus suite (the KhronosGroup family — the
#      Khronos reference scenarios, 86 tests) under vulkan.cat and diffs each
#      PASS/FAIL against Dat3M's shipped VULKAN-Assertions-expected.csv, the
#      trust-the-tool step (the Dat3M analogue of the Alloy 90/90 suite run).
#
# Exits non-zero if any of our verdicts disagrees with its gpuVmm theorem, or if
# Dat3M fails to reproduce its own expected result on any replayed test.
#
# Input (environment variable, required):
#   DAT3M   absolute path to a built checkout of hernanponcedeleon/Dat3M at the
#           pinned commit (dartagnan/target/dartagnan.jar must exist; build with
#           `mvn clean install -DskipTests`).  See PROVENANCE.

set -u

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
: "${DAT3M:?set DAT3M to a built, pinned Dat3M checkout (see PROVENANCE)}"

PINNED_COMMIT=0d5699085d91bca932d20e535e6f9aabb31732ed   # Dat3M 4.5.0

JAR="$DAT3M/dartagnan/target/dartagnan.jar"
CAT="$DAT3M/cat/vulkan.cat"
CSV="$DAT3M/dartagnan/src/test/resources/VULKAN-Assertions-expected.csv"
SUITE="$DAT3M/litmus/VULKAN/KhronosGroup"
LIBS="$DAT3M/dartagnan/target/libs"

for p in "$JAR" "$CAT" "$CSV" "$SUITE"; do
  [ -e "$p" ] || { echo "missing in DAT3M checkout: $p" >&2; exit 2; }
done

# Pin check: the model + tool must be the commit PROVENANCE records.
if command -v git >/dev/null 2>&1 && [ -d "$DAT3M/.git" ]; then
  got="$(git -C "$DAT3M" rev-parse HEAD 2>/dev/null)"
  if [ "$got" != "$PINNED_COMMIT" ]; then
    echo "DAT3M is at $got, not the pinned $PINNED_COMMIT" >&2; exit 2
  fi
fi

JAVA="${JAVA:-java}"
export DAT3M_HOME="$DAT3M"
export LD_LIBRARY_PATH="$LIBS${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export DYLD_LIBRARY_PATH="$LIBS${DYLD_LIBRARY_PATH:+:$DYLD_LIBRARY_PATH}"

verdict() { # <litmus-file> -> PASS | FAIL | ERROR  (stdout)
  "$JAVA" -jar "$JAR" "$CAT" "$1" 2>/dev/null | sed -n 's/^Result: //p' | head -1
}

status=0

# 1. Our five executions.  Each assertion is written so PASS == agrees with the
#    gpuVmm theorem (see each file's header for the theorem it encodes).
echo "# our five gpuVmm executions under Dat3M vulkan.cat (each must be PASS)" >&2
printf '%-28s %-8s %s\n' "our-test" "verdict" "expected"
ours_fail=0
for f in "$HERE"/dat3m-tests/*.litmus; do
  [ -e "$f" ] || continue
  v="$(verdict "$f")"
  printf '%-28s %-8s %s\n' "$(basename "$f")" "${v:-NONE}" "PASS"
  [ "$v" = PASS ] || { ours_fail=$((ours_fail+1)); }
done
if [ "$ours_fail" -ne 0 ]; then
  echo "# our-tests: $ours_fail disagree with their gpuVmm theorem" >&2; status=1
else
  echo "# our-tests: all agree with their gpuVmm theorems" >&2
fi

# 2. Trust-the-tool replay: KhronosGroup family vs Dat3M's own expected CSV.
echo "# replaying Dat3M's KhronosGroup Vulkan suite against its expected results" >&2
pass=0; fail=0
for f in "$SUITE"/*.litmus; do
  [ -e "$f" ] || continue
  rel="litmus/VULKAN/KhronosGroup/$(basename "$f")"
  want="$(sed -n "s#^${rel},##p" "$CSV" | head -1)"
  [ -n "$want" ] || continue                       # only tests with an expected entry
  v="$(verdict "$f")"
  case "$v" in PASS) got=1;; FAIL) got=0;; *) got="E";; esac
  if [ "$got" = "$want" ]; then
    pass=$((pass+1))
  else
    echo "REPRO MISMATCH $(basename "$f"): dartagnan=$v ($got) expected=$want" >&2
    fail=$((fail+1))
  fi
done
echo "# KhronosGroup replay: $pass reproduce expected, $fail mismatch" >&2
[ "$fail" -eq 0 ] || status=1

if [ "$status" -ne 0 ]; then
  echo "# FAIL: a gpuVmm verdict disagrees, or Dat3M did not reproduce an expected result" >&2
else
  echo "# OK: all five agree with gpuVmm, and Dat3M reproduces every expected result" >&2
fi
exit "$status"
