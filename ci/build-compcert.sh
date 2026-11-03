#!/bin/sh
# Builds one CompCert into /opt/cc/<target>, from a private copy of the source.
set -eu
target="$1"
prefix="$2"
work="/tmp/cc-$target"
cp -r /opt/compcert-src "$work"
cd "$work"
./configure -toolprefix "$prefix" -prefix "/opt/cc/$target" -use-external-Flocq -use-external-MenhirLib "$target"
make -j"$(nproc)"
make install
rm -rf "$work"
