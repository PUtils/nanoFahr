#!/usr/bin/env bash
# Build the FHE host capability (src/lib.rs) as a staticlib, build + run its
# decrypt-checked test, and — when the runner compiled in the logic is present —
# link an FHE-enabled runner build/nfrun-fhe (-DNF_FHE). The default build/nfrun
# (test/run.sh) is unchanged and links no FHE: this is an opt-in, trusted/measured
# binding (TRUST.md), separate from anything proved.
set -eo pipefail                          # pipefail: a cargo failure in the native-static-libs pipe must not be swallowed
HERE=$(cd "$(dirname "$0")" && pwd)       # hol/fhe/host
ROOT=$(cd "$HERE/../../.." && pwd)         # repo root
cd "$HERE"

echo "# building the FHE capability staticlib ..."
cargo build --release --lib
LIB="$HERE/target/release/libnf_fhe_host.a"
NATIVE=$(cargo rustc --release --lib -- --print native-static-libs 2>&1 \
         | sed -n 's/.*native-static-libs: //p' | tail -1)

# The faithful capability ingests key-holder ciphertexts and exports ciphertexts; it holds
# no ClientKey, so inputs can no longer be driven from C. The decrypt-checked round-trip is
# the Rust stand-in key-holder test (tests/faithful.rs), which keeps the ClientKey local and
# verifies by offline decrypt.
echo "# building + running the faithful decrypt-checked round-trip test ..."
cargo test --release --test faithful -- --nocapture

CS="$ROOT/hol/vm/compiled/nfrun_compiled.S"
if [ -f "$CS" ]; then
  echo "# linking build/nfrun-fhe (-DNF_FHE) ..."
  mkdir -p "$ROOT/build"
  cc -O2 -std=c11 -DNF_FHE -o "$ROOT/build/nfrun-fhe" \
     "$CS" "$ROOT/hol/vm/rt/nfrt.c" "$LIB" $NATIVE
  echo "# built $ROOT/build/nfrun-fhe (allow the FHE capability with: --allow 13)"
else
  echo "# SKIP build/nfrun-fhe: build hol/vm/compiled first (nfrun_compiled.S), then re-run."
fi
