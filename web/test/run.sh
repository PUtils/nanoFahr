#!/bin/sh
# Builds the C VM of web/ natively and for WebAssembly, and tests each against the HOL4 reference, machineScript.sml and fileScript.sml
# translated to CakeML (hol/ref), which hol/ref/oracle.py checks against the retired machine's recorded answers (tests/golden.py):
#
#   the conformance vectors, incl. sel, on nf_vm.c natively, and compiled by emscripten and run by node, whose engine is Chrome's;
#   whole files, incl. sel, on nfweb.c natively, and as build/web/nfweb.wasm, the module a web page runs, by node;
#   the vectors against the proved Pancake VM in HOL4, hol/vm/test/vmtest, too, when hol/vm/test/run.sh has built it.
#
# With --native it skips the emscripten and node runs and tests only the native C VM, so it needs no browser toolchain and runs in
# the normal test flow (make test). Otherwise it needs clang, emscripten (emcc, and em-config for its clang, which has the
# WebAssembly linker) and node. Either way it needs the reference built for x86-64: NFHOL_REF, by default build/hol/nfhol_ref_x64,
# as hol/vm/test/run.sh writes it. From the repository root: web/test/run.sh [--native]
set -e
NATIVE=0
if [ "$1" = --native ]; then NATIVE=1; fi
B=build/web
T=web/test
: "${NFHOL_REF:=$PWD/build/hol/nfhol_ref_x64}"
export NFHOL_REF
[ -x "$NFHOL_REF" ] || { echo "no HOL4 reference at $NFHOL_REF: run hol/vm/test/run.sh, or set NFHOL_REF"; exit 1; }
mkdir -p $B
CFLAGS="-std=c11 -O2 -ffp-contract=off -Wall -Wextra -Werror"
cc $CFLAGS -Iweb -o $B/vectors $T/vectors.c web/nf_vm.c web/nf_sqrt.c -lm
cc $CFLAGS -Iweb -Itools -o $B/files $T/files.c web/nfweb.c web/nf_vm.c web/nf_sqrt.c tools/nf_file.c -lm
# The native C VM against the HOL4 reference on the vectors (sel included) and whole files, and against the proved Pancake VM on the
# vectors too when it is built: the tightest the tested equivalence gets, since nothing proves the C itself.
# The C loader reads version-2 files (the reverse{} regions) that the version-1 HOL file spec does not model, so whole files are
# compared only inside the spec's version with --max-file-version 1; see docs/design/c-vm-conformance.md.
python3 hol/vm/test/compare.py --ref hol/ref/nf_ref --vm $B/vectors
if [ -x hol/vm/test/vmtest ]; then python3 hol/vm/test/compare.py --ref hol/vm/test/vmtest --vm $B/vectors; fi
python3 hol/vm/test/files.py --ref hol/ref/file_ref --vm $B/files --count 6000 --max-file-version 1
if [ $NATIVE -eq 1 ]; then echo "PASS the native C VM agrees with the reference"; exit 0; fi
make -s web
emcc $CFLAGS -sNODERAWFS -sINITIAL_MEMORY=128MB -sSTACK_SIZE=1MB -Iweb -o $B/vectors_node.js $T/vectors.c web/nf_vm.c web/nf_sqrt.c
printf '#!/bin/sh\nexec node "%s/%s/vectors_node.js"\n' "$PWD" $B > $B/vectors_node
printf '#!/bin/sh\nexec node "%s/%s/files.mjs" "%s/%s/nfweb.wasm"\n' "$PWD" $T "$PWD" $B > $B/files_node
chmod +x $B/vectors_node $B/files_node
python3 hol/vm/test/compare.py --ref hol/ref/nf_ref --vm $B/vectors_node
if [ -x hol/vm/test/vmtest ]; then python3 hol/vm/test/compare.py --ref hol/vm/test/vmtest --vm $B/vectors_node; fi
python3 hol/vm/test/files.py --ref hol/ref/file_ref --vm $B/files_node --count 6000 --batch --max-file-version 1
