#!/bin/sh
# Builds the Pancake VM and runner with cake, and compares them with the Rocq machine (conformance vectors) and with the C loader and VM
# (whole files), and runs tests/system.py against vm_sys_run. From the repository root: CAKE=path/to/cake-arm8-64 hol/vm/test/run.sh, after make has built build/nf_ref.
set -e
: "${CAKE:?set CAKE to the directory holding cake and basis_ffi.c}"
T=hol/vm/test
cat $T/harness.pnk hol/vm/vm.pnk hol/vm/float.pnk > $T/all.pnk
"$CAKE/cake" --pancake --target=arm8 < $T/all.pnk > $T/vm.S
cc -O2 -o $T/vmtest $T/vm.S $T/harness_ffi.c "$CAKE/basis_ffi.c"
cat $T/sysharness.pnk hol/vm/vm.pnk hol/vm/float.pnk hol/vm/sys.pnk > $T/sys_all.pnk
"$CAKE/cake" --pancake --target=arm8 < $T/sys_all.pnk > $T/sys.S
cc -O2 -o $T/systest $T/sys.S $T/sys_ffi.c "$CAKE/basis_ffi.c"
cat hol/vm/vm.pnk hol/vm/float.pnk hol/vm/nfrun.pnk | sed 's/TOPADDR/(@base + 536870912)/' > $T/nfrun_all.pnk
"$CAKE/cake" --pancake --target=arm8 < $T/nfrun_all.pnk > $T/nfrun.S
cc -O2 -o $T/nfruntest $T/nfrun.S $T/nfrun_ffi.c "$CAKE/basis_ffi.c"
cc -O2 -std=c11 -ffp-contract=off -Isrc -Itests -o $T/file_ref $T/file_ref.c src/nf_vm.c src/nf_file.c src/nf_check.c src/nf_sqrt.c -lm
python3 $T/compare.py --ref build/nf_ref --vm $T/vmtest
python3 $T/files.py --ref $T/file_ref --vm $T/nfruntest --count 6000
python3 tests/system.py --ref build/nf_ref --vm $T/systest
# The runner as compiled in the logic (hol/vm/compiled, nfrunCompileTheory), the bytes nfrun_compiled_correct is about, when built.
if [ -f hol/vm/compiled/nfrun_compiled.S ]; then
  cc -O2 -o $T/nfrunlogic hol/vm/compiled/nfrun_compiled.S $T/nfrun_ffi.c "$CAKE/basis_ffi.c"
  python3 $T/files.py --ref $T/file_ref --vm $T/nfrunlogic --count 6000
fi
