#!/bin/sh
# Runs the runner's proved module, hol/wasm/runner/nfrun.wasm, on whole files under node, whose engine is Chrome's, against the HOL4
# reference, as web/test/run.sh does for the C one. Needs node, the module (Holmake in hol/wasm/runner), and the reference: NFHOL_REF, by
# default build/hol/nfhol_ref_x64, as hol/vm/test/run.sh builds it. From the repository root: hol/wasm/test/run.sh
set -e
R=hol/wasm/runner
: "${NFHOL_REF:=$PWD/build/hol/nfhol_ref_x64}"
export NFHOL_REF
[ -x "$NFHOL_REF" ] || { echo "no HOL4 reference at $NFHOL_REF: run hol/vm/test/run.sh, or set NFHOL_REF"; exit 1; }
[ -f $R/nfrun.wasm ] || { echo "no $R/nfrun.wasm: run Holmake in $R"; exit 1; }
mkdir -p build/wasm
printf '#!/bin/sh\nexec node "%s/hol/wasm/test/files.mjs" "%s/%s/nfrun.wasm" "%s/%s/nfrun_wasm.h"\n' "$PWD" "$PWD" $R "$PWD" $R > build/wasm/files_node
chmod +x build/wasm/files_node
python3 hol/vm/test/files.py --ref hol/ref/file_ref --vm build/wasm/files_node --count 6000 --batch
