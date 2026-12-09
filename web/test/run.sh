#!/bin/sh
# Builds the C VM of web/ natively and for WebAssembly, and tests each against the HOL4 reference, machineScript.sml and fileScript.sml
# translated to CakeML (hol/ref), which hol/ref/oracle.py checks against the retired machine's recorded answers (tests/golden.py):
#
#   the conformance vectors, on nf_vm.c natively, and compiled by emscripten and run by node, whose engine is Chrome's;
#   whole files, on nfweb.c natively, and as build/web/nfweb.wasm, the module a web page runs, by node;
#   the conformance vectors against the Pancake VM proved in HOL4, hol/vm/test/vmtest, too, when hol/vm/test/run.sh has built it.
#
# Needs clang, emscripten (emcc, and em-config for its clang, which has the WebAssembly linker), node, and the reference built for x86-64:
# NFHOL_REF, by default build/hol/nfhol_ref_x64, as hol/vm/test/run.sh writes it. From the repository root: web/test/run.sh
set -e
B=build/web
T=web/test
: "${NFHOL_REF:=$PWD/build/hol/nfhol_ref_x64}"
export NFHOL_REF
[ -x "$NFHOL_REF" ] || { echo "no HOL4 reference at $NFHOL_REF: run hol/vm/test/run.sh, or set NFHOL_REF"; exit 1; }
make -s web
CFLAGS="-std=c11 -O2 -ffp-contract=off -Wall -Wextra -Werror"
cc $CFLAGS -Iweb -o $B/vectors $T/vectors.c web/nf_vm.c web/nf_sqrt.c -lm
cc $CFLAGS -Iweb -Itools -o $B/files $T/files.c web/nfweb.c web/nf_vm.c web/nf_sqrt.c tools/nf_file.c -lm
emcc $CFLAGS -sNODERAWFS -sINITIAL_MEMORY=128MB -sSTACK_SIZE=1MB -Iweb -o $B/vectors_node.js $T/vectors.c web/nf_vm.c web/nf_sqrt.c
printf '#!/bin/sh\nexec node "%s/%s/vectors_node.js"\n' "$PWD" $B > $B/vectors_node
printf '#!/bin/sh\nexec node "%s/%s/files.mjs" "%s/%s/nfweb.wasm"\n' "$PWD" $T "$PWD" $B > $B/files_node
chmod +x $B/vectors_node $B/files_node
python3 hol/vm/test/compare.py --ref hol/ref/nf_ref --vm $B/vectors
python3 hol/vm/test/compare.py --ref hol/ref/nf_ref --vm $B/vectors_node
if [ -x hol/vm/test/vmtest ]; then python3 hol/vm/test/compare.py --ref hol/vm/test/vmtest --vm $B/vectors_node; fi
python3 hol/vm/test/files.py --ref hol/ref/file_ref --vm $B/files --count 6000
python3 hol/vm/test/files.py --ref hol/ref/file_ref --vm $B/files_node --count 6000 --batch
