#!/usr/bin/env bash
# Builds the prover and runs its tests: the port of isolationScript.sml, its comparison with the original, the round trips of
# the printer and parser, and the error messages. HOLDIR is HOL4's directory. One Holmake job unless HOLJ says otherwise,
# as on a 16 GB machine another HOL build may be running.
set -eo pipefail
: "${HOLDIR:?set HOLDIR to the HOL4 directory}"
J=${HOLJ:--j1}
cd "$(dirname "$0")"

# Start clean, so every test runs again, not only those whose sources changed.
"$HOLDIR/bin/Holmake" cleanAll >/dev/null
(cd test && "$HOLDIR/bin/Holmake" cleanAll >/dev/null)

quiet() { grep -v -e '^Holmake: Scanning' -e 'HOL warning' -e '^<<HOL' -e '^Saved' -e 'pattern completion' || true; }

echo "== the port: isolation.fp, elaborated and checked by HOL4's kernel"
"$HOLDIR/bin/Holmake" $J isolationFpTheory 2>&1 | quiet
echo "== the port states exactly what isolationScript.sml states"
"$HOLDIR/bin/Holmake" $J isolationFpCheckTheory 2>&1 | quiet
echo "== the printer and the parser"
(cd test && "$HOLDIR/bin/Holmake" $J roundtripTheory 2>&1 | quiet)
echo "== the errors"
(cd test && "$HOLDIR/bin/Holmake" $J errorsTheory 2>&1 | quiet)
echo "== all passed"
