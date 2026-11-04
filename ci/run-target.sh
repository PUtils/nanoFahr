#!/bin/sh
# Builds everything for one CompCert target, runs it, and compares each line with what the
# specification answered. In the nanofahr-ci image the repository is at /src and the output
# of gen_vectors.py at /vectors, both read-only. Set SRC, VECTORS and CCOMP to run elsewhere.
#
# usage: run-target.sh TARGET
set -u
target="$1"
case "$target" in
    aarch64-linux) run=""; vm=vm ;;
    x86_64-macos)  run="arch -x86_64"; vm=vm ;;
    x86_64-linux)  run="qemu-x86_64 -L /usr/x86_64-linux-gnu"; vm=vm ;;
    rv64-linux)    run="qemu-riscv64 -L /usr/riscv64-linux-gnu"; vm=vm ;;
    x86_32-linux)  run="qemu-i386 -L /usr/i686-linux-gnu"; vm=vm32 ;;
    arm-linux)     run="qemu-arm -L /usr/arm-linux-gnueabihf"; vm=vm32 ;;
    ppc-linux)     run="qemu-ppc -cpu g4 -L /usr/powerpc-linux-gnu"; vm=vm32 ;;
    *) echo "FAIL $target: unknown target"; exit 2 ;;
esac
src="${SRC:-/src}"
vectors="${VECTORS:-/vectors}"
cc="${CCOMP:-/opt/cc/$target/bin/ccomp} -O -I$src/src -I$src/tests"
work=$(mktemp -d)
cd "$work" || exit 2
failed=0

check() {
    if [ "$2" = 0 ]; then echo "PASS $target $1"; else echo "FAIL $target $1"; failed=1; fi
}

$cc -o nf_run $src/tests/nf_run.c $src/src/nf_vm.c $src/src/nf_sqrt.c $src/src/nf_check.c; check "builds nf_run" $?
$cc -o nf_sys_run $src/tests/nf_sys_run.c $src/src/nf_vm.c $src/src/nf_sqrt.c $src/src/nf_check.c; check "builds nf_sys_run" $?
$cc -o nf_file_run $src/tests/nf_file_run.c $src/src/nf_file.c; check "builds nf_file_run" $?
$cc -o api_test $src/tests/api_test.c $src/src/nf_vm.c $src/src/nf_sqrt.c $src/src/nf_check.c; check "builds api_test" $?
$cc -o nfas $src/tools/nfas.c $src/src/nf_file.c; check "builds nfas" $?
$cc -o nfrun $src/tools/nfrun.c $src/src/nf_file.c $src/src/nf_vm.c $src/src/nf_sqrt.c $src/src/nf_check.c; check "builds nfrun" $?

$run ./nf_run < "$vectors/$vm.in" > vm.got 2> vm.err; code=$?
[ $code = 0 ] && cmp -s vm.got "$vectors/$vm.want"; check "VM agrees with the specification ($(wc -l < vm.got | tr -d " ") vectors)" $?
$run ./nf_sys_run < $vectors/sys.in > sys.got 2> sys.err; code=$?
[ $code = 0 ] && cmp -s sys.got $vectors/sys.want; check "multi-instance agrees ($(wc -l < sys.got | tr -d " ") lines)" $?
$run ./nf_file_run < $vectors/file.in > file.got 2> file.err; code=$?
[ $code = 0 ] && cmp -s file.got $vectors/file.want; check "loader agrees ($(wc -l < file.got | tr -d " ") files)" $?
$run ./api_test > api.got 2>&1; check "API checks" $?

for name in hello sieve; do
    $run ./nfas "$src/examples/$name.nfahr" -o "$name.nfb" && cmp -s "$name.nfb" "$vectors/$name.nfb"
    check "assembler output for $name matches byte for byte" $?
done
$run ./nfrun --allow 1 $vectors/hello.nfb > hello.got 2>&1; code=$?
[ $code = 0 ] && [ "$(cat hello.got)" = "Hello from nanoFahr" ]; check "hello runs" $?
$run ./nfrun --allow 1 $vectors/sieve.nfb > sieve.got 2>&1; code=$?
[ $code = 25 ] && [ "$(wc -l < sieve.got | tr -d " ")" = 25 ] && [ "$(tail -n 1 sieve.got)" = 97 ]; check "sieve runs" $?
$run ./nfrun $vectors/sieve.nfb > /dev/null 2>&1; code=$?
[ $code = 125 ]; check "sieve is refused without its capability" $?

if [ $failed != 0 ]; then
    for f in vm.err sys.err file.err api.got; do head -n 4 "$f" 2>/dev/null | cut -c1-200; done
fi
exit $failed
