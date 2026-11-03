#!/bin/sh
# Runs every target in the image. See ci/README.md.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
out="$root/build/ci"
python3 "$root/ci/gen_vectors.py" "$root/build/nf_ref" "$root/build/nfas" "$out"
status=0
for target in aarch64-linux x86_64-linux rv64-linux x86_32-linux arm-linux ppc-linux; do
    docker run --rm --network none -v "$root:/src:ro" -v "$out:/vectors:ro" nanofahr-ci \
        sh /src/ci/run-target.sh "$target" || status=1
done
exit $status
