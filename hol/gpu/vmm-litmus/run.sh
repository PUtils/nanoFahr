#!/usr/bin/env bash
#
# Reproduce the gpuVmm litmus fidelity cross-check against the Khronos Vulkan
# memory model (Alloy).  This script runs NOTHING from inside a download
# directory: it takes the Alloy jar and a checkout of the Khronos model as
# inputs (see PROVENANCE for the pinned versions, URLs and sha256s), builds the
# Khronos litmus generator and a minimally-patched command-line runner, runs the
# reference model on the tests that correspond to the gpuVmm executions, and
# prints the reference verdict beside the gpuVmm theorem verdict.
#
# Inputs (environment variables, both required):
#   ALLOY_JAR   absolute path to org.alloytools.alloy.dist.jar  (Alloy v6.2.0)
#   KHRONOS     absolute path to a checkout of KhronosGroup/Vulkan-MemoryModel
#               at the pinned commit (see PROVENANCE)
#
# Everything this script writes goes under a fresh temporary directory; the
# inputs are read-only.  Requires a C++ compiler, a JDK, and awk.

set -u

: "${ALLOY_JAR:?set ALLOY_JAR to the Alloy v6.2.0 jar (see PROVENANCE)}"
: "${KHRONOS:?set KHRONOS to the pinned Khronos Vulkan-MemoryModel checkout (see PROVENANCE)}"

ALLOY_DIR="$KHRONOS/alloy"
[ -f "$ALLOY_DIR/spirv.als" ] || { echo "no spirv.als under $ALLOY_DIR" >&2; exit 2; }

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

run_test() { # <test-basename.test>  ->  prints the model verdict line(s), '|'-joined
  local name="$1"
  "$WORK/litmus.exe" "$name" "$ALLOY_DIR/tests" "$WORK/gen" >/dev/null 2>&1 || { echo GENFAIL; return; }
  java -cp "$ALLOY_JAR:$WORK/classes" RunCommandLine "$WORK/gen/$name.gen" 2>/dev/null \
    | grep -E '^(SATISFIABLE|NOSOLUTION)$' | tr '\n' '|'
  echo
}

# gpuVmm execution  ->  corresponding Khronos litmus test  ->  gpuVmm theorem verdict
# (see RESULTS.md for the full discussion; verdict key: SAT=satisfiable, NOSOL=no solution).
echo
printf '%-20s %-16s %-14s %s\n' "khronos-test" "model-verdict" "gpuVmm-exec" "gpuVmm-theorem-verdict"
printf '%-20s %-16s %-14s %s\n' "corr.test"      "$(run_test corr.test)"      "corr_bad"         "~consistent (forbidden)"
printf '%-20s %-16s %-14s %s\n' "cbarinst.test"  "$(run_test cbarinst.test)"  "mp_barrier_*"     "fresh consistent+drf / stale ~consistent"
printf '%-20s %-16s %-14s %s\n' "fencefence.test" "$(run_test fencefence.test)" "mp_barrier_*"    "(membar variant of the same)"
printf '%-20s %-16s %-14s %s\n' "races.test"     "$(run_test races.test)"     "mp_relaxed_stale" "consistent AND data_race"
printf '%-20s %-16s %-14s %s\n' "noncohmp.test"  "$(run_test noncohmp.test)"  "(sync MP support)" "rel/acq MP: race-free, stale forbidden"
echo
echo "# run_all: diff every upstream test's model verdict against its shipped .ref" >&2
