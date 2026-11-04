#!/bin/sh
# Inside the nanofahr-ci image, with this directory at /p.
cd /tmp || exit 2
run() {
    target="$1"; shift
    for f in probe probe2; do
        echo "=== $target $f"
        /opt/cc/"$target"/bin/ccomp -O -o a /p/"$f".c && "$@" ./a
    done
}
run aarch64-linux env
run x86_64-linux qemu-x86_64 -L /usr/x86_64-linux-gnu
run rv64-linux qemu-riscv64 -L /usr/riscv64-linux-gnu
run x86_32-linux qemu-i386 -L /usr/i686-linux-gnu
run arm-linux qemu-arm -L /usr/arm-linux-gnueabihf
run ppc-linux qemu-ppc -cpu g4 -L /usr/powerpc-linux-gnu
