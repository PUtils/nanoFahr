#!/bin/sh
# Builds and runs backend B's x86-64 code on an x86-64 Linux machine, from the files bench/run_x64.sh writes (api.S, x64_*.S and
# the .nfb files) gathered in DIR: the check against nf_run_slow for bench/a64's programs, then the four workloads timed against
# vm_fast and C, best of RUNS, each run checked against the VM, and in Python, Lua and LuaJIT (bench/interp, installed with apt-get
# where they are missing and it can). From the repository root:
#   bench/x64/linux.sh DIR [RUNS]
set -e
G=$1; RUNS=${2:-5}
[ "$(uname -m)" = x86_64 ] || { echo "FAIL: not an x86-64 machine"; exit 1; }
O=$(mktemp -d)
RT="hol/vm/rt/nf_vm.c tools/nf_file.c $G/api.S"
cc -O2 -std=c11 -Ihol/vm/rt -Itools -o $O/check_x64 bench/x64/check.c $RT $G/x64_t_*.S
cc -O2 -std=c11 -Ihol/vm/rt -Itools -o $O/bench_x64 bench/x64/bench_x64.c bench/native.c $RT \
  $G/x64_sieve.S $G/x64_matmul.S $G/x64_fib.S $G/x64_hash.S $G/x64_fibp.S
grep -m1 'model name' /proc/cpuinfo || true
nproc; cc --version | head -1; date -u
$O/check_x64 $G
uptime
$O/bench_x64 $G "$RUNS"
if ! command -v lua5.4 >/dev/null || ! command -v luajit >/dev/null; then
  (apt-get update -qq && apt-get install -y -qq lua5.4 luajit) >/dev/null 2>&1 || true
fi
python3 bench/interp/run.py "$RUNS"
