#!/usr/bin/env bash
# Builds the prover and runs its tests: the ports of isolationScript.sml, vm/vmStepScript.sml, vm/vmHostScript.sml and vm/vmHostIoScript.sml and the per-instruction theories (ops/), their pages, their comparisons with the originals, the proof of the round
# trip of the printer and parser and the test that fpSyntax.sml is what is proved, the other round trips, and the error messages. HOLDIR is HOL4's directory. One Holmake job unless HOLJ says otherwise,
# as on a 16 GB machine another HOL build may be running.
set -eo pipefail
: "${HOLDIR:?set HOLDIR to the HOL4 directory}"
J=${HOLJ:--j1}
cd "$(dirname "$0")"

# Start clean, so every test runs again, not only those whose sources changed.
"$HOLDIR/bin/Holmake" cleanAll >/dev/null
(cd test && "$HOLDIR/bin/Holmake" cleanAll >/dev/null)
(cd proof && "$HOLDIR/bin/Holmake" cleanAll >/dev/null)
(cd vm && "$HOLDIR/bin/Holmake" cleanAll >/dev/null)

quiet() { grep -v -e '^Holmake: Scanning' -e 'HOL warning' -e '^<<HOL' -e '^Saved' -e 'pattern completion' || true; }

echo "== the port: isolation.fp, elaborated and checked by HOL4's kernel"
"$HOLDIR/bin/Holmake" $J isolationFpTheory 2>&1 | quiet
echo "== the port, rendered: each theorem's proof folded, the goal of each step, and what each theorem rests on"
page=../build/prover/isolation.html
proofs=$(grep -o '<details class="proof">' "$page" | wc -l | tr -d ' ')
theorems=$(grep -c '^theorem ' isolation.fp)
[ "$proofs" = "$theorems" ] || { echo "FAIL: $page folds $proofs proofs, and isolation.fp has $theorems theorems"; exit 1; }
grep -q 'class="goal"' "$page" || { echo "FAIL: $page shows no goal"; exit 1; }
grep -q 'none resting on an oracle or an axiom' "$page" || { echo "FAIL: $page does not say what the theorems rest on"; exit 1; }
echo "$page: $proofs proofs, $(grep -o 'class="goal"' "$page" | wc -l | tr -d ' ') goals"
echo "== isolationScript.sml as HOL4 wrote it, replayed step by step and rendered goal by goal"
"$HOLDIR/bin/Holmake" $J isolationPageTheory 2>&1 | quiet
spage=../build/prover/isolationScript.html
grep -q 'class="goal"' "$spage" || { echo "FAIL: $spage shows no goal"; exit 1; }
! grep -q 'The goals stop at line' "$spage" || { echo "FAIL: $spage has a proof whose replay stops early"; exit 1; }
echo "$spage: $(grep -o '<details class="proof">' "$spage" | wc -l | tr -d ' ') proofs, $(grep -o 'class="goal"' "$spage" | wc -l | tr -d ' ') goals, every proof replayed to the end"
echo "== the port states exactly what isolationScript.sml states"
"$HOLDIR/bin/Holmake" $J isolationFpCheckTheory 2>&1 | quiet
echo "== the VM port: vmStep.fp, elaborated and checked by HOL4's kernel (needs CAKEMLDIR and hol/vm's theories built)"
(cd vm && "$HOLDIR/bin/Holmake" $J vmStepFpTheory 2>&1 | quiet)
page=../build/prover/vmStep.html
proofs=$(grep -o '<details class="proof">' "$page" | wc -l | tr -d ' ')
theorems=$(grep -c '^theorem ' vmStep.fp)
[ "$proofs" = "$theorems" ] || { echo "FAIL: $page folds $proofs proofs, and vmStep.fp has $theorems theorems"; exit 1; }
grep -q 'none resting on an oracle or an axiom' "$page" || { echo "FAIL: $page does not say what the theorems rest on"; exit 1; }
echo "$page: $proofs proofs"
echo "== the VM port states exactly what vmStepScript.sml states"
(cd vm && "$HOLDIR/bin/Holmake" $J vmStepFpCheckTheory 2>&1 | quiet)
echo "== the VM port: vmHost.fp, elaborated and checked by HOL4's kernel"
(cd vm && "$HOLDIR/bin/Holmake" $J vmHostFpTheory 2>&1 | quiet)
page=../build/prover/vmHost.html
proofs=$(grep -o '<details class="proof">' "$page" | wc -l | tr -d ' ')
theorems=$(grep -c '^theorem ' vmHost.fp)
[ "$proofs" = "$theorems" ] || { echo "FAIL: $page folds $proofs proofs, and vmHost.fp has $theorems theorems"; exit 1; }
grep -q 'none resting on an oracle or an axiom' "$page" || { echo "FAIL: $page does not say what the theorems rest on"; exit 1; }
echo "$page: $proofs proofs"
echo "== the VM port states exactly what vmHostScript.sml states"
(cd vm && "$HOLDIR/bin/Holmake" $J vmHostFpCheckTheory 2>&1 | quiet)
echo "== the VM port: vmHostIo.fp, elaborated and checked by HOL4's kernel"
(cd vm && "$HOLDIR/bin/Holmake" $J vmHostIoFpTheory 2>&1 | quiet)
page=../build/prover/vmHostIo.html
proofs=$(grep -o '<details class="proof">' "$page" | wc -l | tr -d ' ')
theorems=$(grep -c '^theorem ' vmHostIo.fp)
[ "$proofs" = "$theorems" ] || { echo "FAIL: $page folds $proofs proofs, and vmHostIo.fp has $theorems theorems"; exit 1; }
grep -q 'none resting on an oracle or an axiom' "$page" || { echo "FAIL: $page does not say what the theorems rest on"; exit 1; }
echo "$page: $proofs proofs"
echo "== the VM port states exactly what vmHostIoScript.sml states"
(cd vm && "$HOLDIR/bin/Holmake" $J vmHostIoFpCheckTheory 2>&1 | quiet)
echo "== the per-instruction ports: their shared lemmas, vmOps.fp, with no oracle or axiom"
(cd vm && "$HOLDIR/bin/Holmake" $J vmOpsFpCheckTheory 2>&1 | quiet)
echo "== the host calls' ports: their shared lemmas, vmHostOps.fp, with no oracle or axiom"
(cd vm && "$HOLDIR/bin/Holmake" $J vmHostOpsFpCheckTheory 2>&1 | quiet)
# Each opcode's port, elaborated and checked by HOL4's kernel, then compared with its original.
ops="T1 T2 T3 T4 T5 T6 T7 T8 T16 T17 T18 T19 T20 T21 T22 T23 T24 T25 T26 T27 T28 T29 T30 T31
     T32 T33 T34 T35 T36 T37 T38 T39 T48 T49 T50 T51 T64 T65 T80 T81 T82 T83
     T96 T97 T98 T99 T100 T101 T102 T104 T105 T106 T107 T108 Ill"
for n in $ops; do
  op=vmOp$n
  echo "== the VM port: ops/$op.fp, elaborated and checked by HOL4's kernel"
  (cd vm && "$HOLDIR/bin/Holmake" $J ${op}FpTheory 2>&1 | quiet)
  page=../build/prover/$op.html
  proofs=$(grep -o '<details class="proof">' "$page" | wc -l | tr -d ' ')
  theorems=$(grep -c '^theorem ' ops/$op.fp)
  [ "$proofs" = "$theorems" ] || { echo "FAIL: $page folds $proofs proofs, and ops/$op.fp has $theorems theorems"; exit 1; }
  grep -q 'none resting on an oracle or an axiom' "$page" || { echo "FAIL: $page does not say what the theorems rest on"; exit 1; }
  echo "$page: $proofs proofs"
  echo "== the VM port states exactly what ${op}Script.sml states"
  (cd vm && "$HOLDIR/bin/Holmake" $J ${op}FpCheckTheory 2>&1 | quiet)
done
echo "== the round trip of the printer and the parser, proved by HOL4's kernel"
(cd proof && "$HOLDIR/bin/Holmake" $J fpPrintOkTheory 2>&1 | quiet)
echo "== fpSyntax.sml prints and parses as the proved functions do"
(cd test && "$HOLDIR/bin/Holmake" $J sameTheory 2>&1 | quiet)
echo "== the printer and the parser, tested"
(cd test && "$HOLDIR/bin/Holmake" $J roundtripTheory 2>&1 | quiet)
echo "== the errors"
(cd test && "$HOLDIR/bin/Holmake" $J errorsTheory 2>&1 | quiet)
echo "== all passed"
