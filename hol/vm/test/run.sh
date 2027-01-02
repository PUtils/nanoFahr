#!/bin/sh
# Builds the Pancake VM and the runner with cake, and tests each against the HOL4 reference, machineScript.sml and
# fileScript.sml translated to CakeML (hol/ref), which hol/ref/oracle.py checks against the retired Rocq and C oracles' recorded answers
# (tests/golden.py): the conformance vectors, whole files, and tests/system.py for several instances, tests/simd.py for the v128
# module, and the threads runtime, on tests/threads.py. Then, when hol/vm/compiled has been built, the runner and the C API as
# compiled in the logic, the bytes nfrun_compiled_correct and the from-C theorems are about: the runner on whole files and as nfrun
# with nfas on tests/asm.py, and the C API on the conformance vectors, tests/system.py and tests/simd.py.
# From the repository root: CAKE=path/to/cake-arm8-64 hol/vm/test/run.sh
set -e
: "${CAKE:?set CAKE to the directory holding cake and basis_ffi.c}"
T=hol/vm/test
B=build/hol
mkdir -p $B
# The reference: Holmake in hol/ref writes the sexp (make proofs). CakeML's Arm64 backend cannot run float arithmetic, so it is built
# for x86-64, which runs under Rosetta on Apple Silicon.
[ -f hol/ref/nfhol_ref.sexp ] || { echo "build hol/ref first: (cd hol/ref && Holmake -j2)"; exit 1; }
"$CAKE/cake" --sexp=true --target=x64 < hol/ref/nfhol_ref.sexp > $B/nfhol_ref_x64.S
cc -arch x86_64 -O2 -o $B/nfhol_ref_x64 $B/nfhol_ref_x64.S "$CAKE/basis_ffi.c" -lm
export NFHOL_REF=$PWD/$B/nfhol_ref_x64
R=hol/ref
cat $T/harness.pnk hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk > $T/all.pnk
"$CAKE/cake" --pancake --target=arm8 < $T/all.pnk > $T/vm.S
cc -O2 -o $T/vmtest $T/vm.S $T/harness_ffi.c "$CAKE/basis_ffi.c" -lm
cat $T/sysharness.pnk hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/sys.pnk > $T/sys_all.pnk
"$CAKE/cake" --pancake --target=arm8 < $T/sys_all.pnk > $T/sys.S
cc -O2 -o $T/systest $T/sys.S $T/sys_ffi.c "$CAKE/basis_ffi.c" -lm
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/fast.pnk hol/vm/nfrun.pnk | sed 's/TOPADDR/(@base + 536870912)/' > $T/nfrun_all.pnk
"$CAKE/cake" --pancake --target=arm8 < $T/nfrun_all.pnk > $T/nfrun.S
cc -O2 -o $T/nfruntest $T/nfrun.S $T/nfrun_ffi.c "$CAKE/basis_ffi.c" -lm
cc -O2 -std=c11 -Wall -Wextra -Itools -o $B/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
python3 tests/reverse/check.py --nfas $B/nfas
python3 $R/compare.py --ref tests/oracle/nf_ref --hol $NFHOL_REF
python3 tests/file.py --ref tests/oracle/nf_ref --vm $R/file_mode
python3 $T/compare.py --ref $R/nf_ref --vm $T/vmtest
python3 $T/files.py --ref $R/file_ref --vm $T/nfruntest --count 6000
python3 tests/system.py --ref $R/nf_ref --vm $T/systest
python3 tests/simd.py --ref $R/nf_ref --vm $T/vmtest
hol/vm/test/threads_build.sh
python3 tests/threads.py --bin build/threads/threads_harness
if [ -f hol/vm/compiled/nfrun_compiled.S ]; then
  cc -O2 -o $T/nfrunlogic hol/vm/compiled/nfrun_compiled.S $T/nfrun_ffi.c "$CAKE/basis_ffi.c" -lm
  python3 $T/files.py --ref $R/file_ref --vm $T/nfrunlogic --count 6000
  cc -O2 -std=c11 -o $B/nfrun hol/vm/compiled/nfrun_compiled.S hol/vm/rt/nfrt.c
  python3 tests/asm.py --nfas $B/nfas --nfrun $B/nfrun
else
  echo "SKIP the runner compiled in the logic: build hol/vm/compiled first"
fi

# The C API as compiled in the logic (hol/vm/compiled/api_compiled.S): the bytes libnfvm.a ships
# and the from-C theorems are about, exercised through the same vectors and system tests.
if [ -f hol/vm/compiled/api_compiled.S ]; then
  cc -O2 -std=c11 -Wall -Wextra -Ihol/vm/rt -o $B/api_test hol/vm/compiled/api_compiled.S hol/vm/rt/nf_vm.c $T/api_test.c
  cc -O2 -std=c11 -Wall -Wextra -Ihol/vm/rt -o $B/api_vectors hol/vm/compiled/api_compiled.S hol/vm/rt/nf_vm.c $T/api_harness.c
  rm -f $B/api_sys_vectors && cp $B/api_vectors $B/api_sys_vectors
  $B/api_test
  python3 $T/compare.py --ref $R/nf_ref --vm $B/api_vectors
  python3 tests/system.py --ref $R/nf_ref --vm $B/api_sys_vectors
  python3 tests/simd.py --ref $R/nf_ref --vm $B/api_vectors
else
  echo "api conformance SKIPPED: hol/vm/compiled/api_compiled.S absent -- proved-bytes conformance NOT run (build hol/vm/compiled first)"
fi
