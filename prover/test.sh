#!/usr/bin/env bash
# Builds the prover and runs its tests: the port of isolationScript.sml, its comparison with the original, the proof of the round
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

quiet() { grep -v -e '^Holmake: Scanning' -e 'HOL warning' -e '^<<HOL' -e '^Saved' -e 'pattern completion' || true; }

echo "== the port: isolation.fp, elaborated and checked by HOL4's kernel"
"$HOLDIR/bin/Holmake" $J isolationFpTheory 2>&1 | quiet
echo "== the port states exactly what isolationScript.sml states"
"$HOLDIR/bin/Holmake" $J isolationFpCheckTheory 2>&1 | quiet
echo "== the round trip of the printer and the parser, proved by HOL4's kernel"
(cd proof && "$HOLDIR/bin/Holmake" $J fpPrintOkTheory 2>&1 | quiet)
echo "== fpSyntax.sml prints and parses as the proved functions do"
(cd test && "$HOLDIR/bin/Holmake" $J sameTheory 2>&1 | quiet)
echo "== the printer and the parser, tested"
(cd test && "$HOLDIR/bin/Holmake" $J roundtripTheory 2>&1 | quiet)
echo "== the errors"
(cd test && "$HOLDIR/bin/Holmake" $J errorsTheory 2>&1 | quiet)
echo "== all passed"
