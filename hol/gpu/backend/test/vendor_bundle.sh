#!/bin/sh
# vendor_bundle.sh CODE OUT.tar.gz [FAHRDRAW]: pack what vendor_linux.sh needs to test the Vulkan backend on another machine.
# CODE holds the SPIR-V that HOL printed, one directory per set as check_gpu.py --hol writes them: ops-spirv, fl-spirv, spirv,
# fd-spirv. The wide set's SPIR-V (wide-spirv) is written here by fgtr, the translator compiled from HOL (FGTR, default
# ../fgtr/compiled/fgtr), which prints what HOL's fgtr gives. FAHRDRAW is the fahrdraw checkout (default ../../../../../fahrdraw from here). CAKE is the directory of CakeML's
# compiler (default the one fahrdraw's Makefile uses), which writes FahrGPU's interpreter as x64 assembly for fahrdraw's check.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
CODE=$(cd "$1" && pwd); OUT=$2; FD=$(cd "${3:-$HERE/../../../../../fahrdraw}" && pwd)
CAKE=${CAKE:-$HOME/CLionProjects/proof-tools/cake-arm8/cake-arm8-64}; NF=$HERE/../../interp
T=$(mktemp -d)
mkdir -p "$T/b/hol/gpu/backend" "$T/b/hol/gpu/interp" "$T/b/fahrdraw" "$T/b/code"
cp -R "$HERE" "$T/b/hol/gpu/backend/test"
cp -R "$HERE/../../interp/test" "$T/b/hol/gpu/interp/test"
cp -R "$FD/tools" "$FD/tests" "$T/b/fahrdraw/"
mkdir -p "$T/b/fahrdraw/third_party/nanoFahr/hol/gpu/interp"   # where fahrdraw's tools find the interpreter
cp -R "$HERE/../../interp/test" "$T/b/fahrdraw/third_party/nanoFahr/hol/gpu/interp/test"
mkdir -p "$T/b/fahrdraw/build"
cat "$NF/test/harness_load.pnk" "$NF/gpu.pnk" "$NF/gpuops.pnk" "$NF/gpuload.pnk" | "$CAKE/cake" --pancake --target=x64 > "$T/b/fahrdraw/build/fdinterp.S"
cp "$CAKE/basis_ffi.c" "$T/b/fahrdraw/build/"
for s in ops-spirv fl-spirv spirv fd-spirv; do cp -R "$CODE/$s" "$T/b/code/"; done
mkdir -p "$T/b/code/wide-spirv"
(cd "$HERE" && python3 -c "
import os, random, sys, wide, check_gpu as cg
for i, t in enumerate(wide.tests(random.Random(1))):
    cg.write_kernel('spirv', os.path.join(sys.argv[1], 'w%d.spirv' % i), None, len(t['handles']), t, sys.argv[2])
" "$T/b/code/wide-spirv" "${FGTR:-$HERE/../fgtr/compiled/fgtr}")
find "$T/b" -name __pycache__ -prune -exec rm -rf {} +
tar -czf "$OUT" -C "$T" b
rm -rf "$T"
echo "wrote $OUT"
