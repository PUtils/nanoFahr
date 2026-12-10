#!/bin/sh
# Tests build/nfkeygen: it writes the number of key bytes asked, from the OS entropy source, and refuses bad arguments.
# From the repository root: tests/keygen/run.sh
set -e
B=build/nfkeygen
[ -x "$B" ] || { echo "build $B first: make tools"; exit 1; }
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
fail=0
say() { echo "FAIL: $1"; fail=1; }

[ "$("$B" 32 | wc -c | tr -d ' ')" = 32 ] || say "32 bytes to stdout"
[ "$("$B" 1 | wc -c | tr -d ' ')" = 1 ] || say "1 byte"
[ "$("$B" 1000 | wc -c | tr -d ' ')" = 1000 ] || say "1000 bytes (past one 256-byte chunk)"
"$B" 48 -o "$t/k" && [ "$(wc -c < "$t/k" | tr -d ' ')" = 48 ] || say "-o writes a file"
"$B" 32 > "$t/a"; "$B" 32 > "$t/b"; cmp -s "$t/a" "$t/b" && say "two runs are the same"

for bad in "" "0" "abc" "-5" "12 34"; do
    # shellcheck disable=SC2086
    "$B" $bad > /dev/null 2>&1 && say "took bad argument [$bad]" || [ $? -eq 2 ] || say "wrong exit for [$bad]"
done
"$B" 8 -o > /dev/null 2>&1 && say "took -o with no file" || [ $? -eq 2 ] || say "wrong exit for -o with no file"

[ $fail -eq 0 ] && echo "keygen: nfkeygen writes the bytes asked and refuses bad arguments"
exit $fail
