#!/usr/bin/env bash
#
# Reproduce AND check the gpuVmm litmus fidelity cross-check against the Khronos
# Vulkan memory model (Alloy).  This script runs NOTHING from inside a download
# directory: it takes the Alloy jar and a checkout of the Khronos model as
# inputs (see PROVENANCE for the pinned versions, URLs and sha256s), verifies the
# pinned model/generator/runner files by content hash, builds the Khronos litmus
# generator and a minimally-patched command-line runner, then:
#
#   1. runs EVERY Khronos litmus test through the model and diffs each verdict
#      against the reference verdict shipped with that test (the whole-suite
#      reproduction);
#   2. runs our own tests under ./tests (store buffering) and diffs each verdict
#      against the expected verdict embedded in the test;
#   3. prints the model verdict beside the gpuVmm theorem verdict for the five
#      executions that map onto Khronos tests.
#
# The script exits non-zero if ANY verdict differs from its reference, so CI
# fails the moment the model's answer on any test changes.  Everything it writes
# goes under a fresh temporary directory; the inputs are read-only.  Requires a
# C++ compiler, a JDK, awk and sha256sum (or shasum).
#
# Inputs (environment variables, both required):
#   ALLOY_JAR   absolute path to org.alloytools.alloy.dist.jar  (Alloy v6.2.0)
#   KHRONOS     absolute path to a checkout of KhronosGroup/Vulkan-MemoryModel
#               at the pinned commit (see PROVENANCE)

set -u

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

: "${ALLOY_JAR:?set ALLOY_JAR to the Alloy v6.2.0 jar (see PROVENANCE)}"
: "${KHRONOS:?set KHRONOS to the pinned Khronos Vulkan-MemoryModel checkout (see PROVENANCE)}"

ALLOY_DIR="$KHRONOS/alloy"
[ -f "$ALLOY_DIR/spirv.als" ] || { echo "no spirv.als under $ALLOY_DIR" >&2; exit 2; }

sha256() { # <file> -> bare hex digest
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | awk '{print $1}'
  else shasum -a 256 "$1" | awk '{print $1}'; fi
}

# 0. Verify the pinned model / generator / runner files by content hash, taking
#    the expected digests straight from PROVENANCE.  This pins the model content
#    independently of how the checkout was obtained.
echo "# verifying pinned model files against PROVENANCE" >&2
hashfail=0
while read -r rel want; do
  [ -n "$rel" ] || continue
  got="$(sha256 "$KHRONOS/$rel")"
  if [ "$got" != "$want" ]; then
    echo "HASH MISMATCH: $rel: got $got, want $want" >&2; hashfail=1
  fi
done < <(awk '/^alloy\// {print $1, $2}' "$HERE/PROVENANCE")
[ "$hashfail" -eq 0 ] || { echo "model file hash check failed" >&2; exit 2; }

WORK="$(mktemp -d "${TMPDIR:-/tmp}/gpuvmm-fidelity.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/classes" "$WORK/gen"

echo "# building the Khronos litmus generator" >&2
g++ "$ALLOY_DIR/litmus.cpp" -std=c++11 -Wall -o "$WORK/litmus.exe" || exit 2

# The upstream runner was written for an Alloy 5 snapshot; one line names the
# old solver enum.  Patch only that line to the Alloy 6 SATFactory default
# (bundled SAT4J).  We compile the patched copy ourselves and never execute the
# .class files that ship in the checkout.
echo "# patching + compiling the command-line runner" >&2
sed 's#options.solver = A4Options.SatSolver.SAT4J;#options.solver = kodkod.engine.satlab.SATFactory.DEFAULT;#' \
    "$ALLOY_DIR/RunCommandLine.java" > "$WORK/RunCommandLine.java"
javac -cp "$ALLOY_JAR" -d "$WORK/classes" "$WORK/RunCommandLine.java" || exit 2

cp "$ALLOY_DIR/spirv.als" "$WORK/gen/"

model_verdict() { # <testsdir> <test-basename.test>  ->  '|'-joined SAT/NOSOL lines (stdout)
  local dir="$1" name="$2"
  "$WORK/litmus.exe" "$name" "$dir" "$WORK/gen" >/dev/null 2>&1 || { echo GENFAIL; return; }
  java -cp "$ALLOY_JAR:$WORK/classes" RunCommandLine "$WORK/gen/$name.gen" 2>/dev/null \
    | grep -E '^(SATISFIABLE|NOSOLUTION)$' | tr '\n' '|'
  echo
}

# check_dir diffs each test's model verdict against the .ref the generator
# emits from that test's embedded expectation.  Returns the fail count.
check_dir() { # <testsdir> <label>
  local dir="$1" label="$2" pass=0 fail=0
  for tf in "$dir"/*.test; do
    [ -e "$tf" ] || continue
    local name got ref
    name="$(basename "$tf")"
    got="$(model_verdict "$dir" "$name")"
    ref="$(tr '\n' '|' < "$WORK/gen/$name.ref" 2>/dev/null)"
    if [ -n "$ref" ] && [ "$got" = "$ref" ]; then
      pass=$((pass+1))
    else
      echo "VERDICT CHANGED [$label] $name: model=$got ref=${ref:-MISSING}" >&2
      fail=$((fail+1))
    fi
  done
  echo "# $label: $pass pass, $fail fail" >&2
  return "$fail"
}

status=0

# 1. Whole Khronos suite: every test's model verdict vs its shipped reference.
echo "# checking the whole Khronos litmus suite against its shipped references" >&2
check_dir "$ALLOY_DIR/tests" "khronos-suite" || status=1

# 2. Our own tests (store buffering): model verdict vs the embedded expectation.
if [ -d "$HERE/tests" ]; then
  echo "# checking our own tests (./tests) against their embedded expectations" >&2
  check_dir "$HERE/tests" "our-tests" || status=1
fi

# 3. The five mapped executions, model verdict beside the gpuVmm theorem.
echo
printf '%-20s %-16s %-14s %s\n' "khronos-test" "model-verdict" "gpuVmm-exec" "gpuVmm-theorem-verdict"
printf '%-20s %-16s %-14s %s\n' "corr.test"      "$(model_verdict "$ALLOY_DIR/tests" corr.test)"      "corr_bad"         "~consistent (forbidden)"
printf '%-20s %-16s %-14s %s\n' "cbarinst.test"  "$(model_verdict "$ALLOY_DIR/tests" cbarinst.test)"  "mp_barrier_*"     "fresh consistent+drf / stale ~consistent"
printf '%-20s %-16s %-14s %s\n' "fencefence.test" "$(model_verdict "$ALLOY_DIR/tests" fencefence.test)" "mp_barrier_*"    "(membar variant of the same)"
printf '%-20s %-16s %-14s %s\n' "races.test"     "$(model_verdict "$ALLOY_DIR/tests" races.test)"     "mp_relaxed_stale" "consistent AND data_race"
printf '%-20s %-16s %-14s %s\n' "noncohmp.test"  "$(model_verdict "$ALLOY_DIR/tests" noncohmp.test)"  "(sync MP support)" "rel/acq MP: race-free, stale forbidden"
printf '%-20s %-16s %-14s %s\n' "sb_relaxed.test(ours)" "$(model_verdict "$HERE/tests" sb_relaxed.test)" "sb_relaxed"   "consistent (allowed)"
echo

if [ "$status" -ne 0 ]; then
  echo "# FAIL: at least one model verdict changed from its reference" >&2
else
  echo "# OK: every model verdict matches its reference" >&2
fi
exit "$status"
