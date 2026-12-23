#!/bin/sh
# vendor_mac.sh FAHRDRAW FGTR: vendor_linux.sh's run on this Mac's GPU through Metal, with the MSL kernels, and the wide set. The
# kernels marked "HOL" are written by fgtr, the translator compiled from HOL (fgtr_semantics: it prints what HOL's fgtr gives).
# Writes vendor-results-apple.txt.
set -e
FD=$1; FG=$2
T=$(cd "$(dirname "$0")" && pwd)
R=$(mktemp -d)/metal_run
swiftc -O "$T/metal_run.swift" -o "$R" 2> /dev/null
OUT=$(pwd)/vendor-results-apple.txt
cd "$T"
{
  echo "macOS $(sw_vers -productVersion) ($(sw_vers -buildVersion)), $(sysctl -n machdep.cpu.brand_string)"
  "$R" < /dev/null 2>&1
  echo "== Python port: float operations";  python3 check_gpu.py --target metal --ops --count 30000 --run "$R" 2>&1 | tail -1
  echo "== Python port: random with floats"; python3 check_gpu.py --target metal --floats --count 200 --seed 7 --run "$R" 2>&1 | tail -1
  echo "== Python port: integer kernels";   python3 check_gpu.py --target metal --count 1000 --seed 7 --run "$R" 2>&1 | tail -1
  echo "== HOL: float operations";          python3 check_gpu.py --target metal --ops --count 3000 --fgtr "$FG" --run "$R" 2>&1 | tail -1
  echo "== HOL: random with floats";        python3 check_gpu.py --target metal --floats --count 60 --seed 7 --fgtr "$FG" --run "$R" 2>&1 | tail -1
  echo "== HOL: integer kernels";           python3 check_gpu.py --target metal --count 300 --seed 7 --fgtr "$FG" --run "$R" 2>&1 | tail -1
  echo "== HOL: fahrdraw";                  python3 fahrdraw_gpu.py --fahrdraw "$FD" --target metal --count 40 --fgtr "$FG" --run "$R" 2>&1 | tail -4
  echo "== HOL: wide set";                  python3 check_gpu.py --target metal --wide --fahrdraw "$FD" --fgtr "$FG" --run "$R" 2>&1 | tail -2
} 2>&1 | tee "$OUT"
