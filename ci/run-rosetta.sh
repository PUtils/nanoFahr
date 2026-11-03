#!/bin/sh
# x86_64-macos, under Rosetta. Builds its own CompCert the first time, into build/ci/cc-x86_64-macos.
# Needs the opam switch from docs/setup.md, and ci/run-all.sh to have written build/ci.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
prefix="$root/build/ci/cc-x86_64-macos"
if [ ! -x "$prefix/bin/ccomp" ]; then
    work=$(mktemp -d)
    opam source coq-compcert.3.18 --dir="$work/cc"
    cd "$work/cc"
    ./configure -prefix "$prefix" -use-external-Flocq -use-external-MenhirLib x86_64-macos
    make -j4
    make install
    cd "$root"
    rm -rf "$work"
fi
SRC="$root" VECTORS="$root/build/ci" CCOMP="$prefix/bin/ccomp" sh "$root/ci/run-target.sh" x86_64-macos
