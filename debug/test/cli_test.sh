#!/bin/sh
# Drive the nfdbg wire protocol over a pipe and check the replies. Needs build/nfdbg and build/nfas.
set -eu

here=$(cd "$(dirname "$0")/.." && pwd)
top=$(cd "$here/.." && pwd)
nfas="$top/build/nfas"
nfdbg="$top/build/nfdbg"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

"$nfas" "$top/examples/sieve.nfahr" -o "$tmp/sieve.nfb" -g

out=$(printf '%s\n' state src 'break 7' continue func frame rstep 'seek 0' quit \
      | "$nfdbg" "$tmp/sieve.nfb" "$tmp/sieve.nfb.nfdbg")

fail() { echo "cli_test FAIL: $1"; echo "--- output ---"; echo "$out"; exit 1; }

echo "$out" | grep -q '"nfdbg":1,"has_debug":true'                 || fail "banner / has_debug"
echo "$out" | grep -q '"path":"[^"]*examples/sieve.nfahr","line":11' || fail "src at line 11"
echo "$out" | grep -q '"ok":true'                                   || fail "break ack"
echo "$out" | grep -q '"pc":7'                                      || fail "continue stops at breakpoint pc 7"
echo "$out" | grep -q '"ret_reg":15'                                || fail "frame ret_reg 15"
echo "$out" | grep -q '"func":"body"'                               || fail "func name at pc 7 (body)"

# a bytecode-level run with no sidecar still works
out2=$(printf '%s\n' state 'step 3' regs 'src' quit | "$nfdbg" "$tmp/sieve.nfb")
echo "$out2" | grep -q '"has_debug":false' || { echo "cli_test FAIL: no-sidecar banner"; echo "$out2"; exit 1; }
echo "$out2" | grep -q '"src":null'        || { echo "cli_test FAIL: src null without debug"; echo "$out2"; exit 1; }

echo "cli_test OK"
