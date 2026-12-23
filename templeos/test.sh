#!/bin/bash
# Runs nanoFahr's VM in TempleOS, under QEMU, and checks it against macOS. From the repository root:
#
#   templeos/test.sh               the four benchmarks, then the conformance vectors
#   templeos/test.sh bench         the benchmarks only
#   templeos/test.sh vectors       the vectors only
#
# 1. templeos/NfVm.HC must be what templeos/c2hc.py makes of the C today.
# 2. The benchmarks of bench/programs, assembled by nfas, are run on macOS by nfrun, the runner proved in HOL4 (NFRUN, default
#    build/nfrun, from make tools), for its exit status; and by web/test/files.c around the C VM, for the halt value, pc,
#    registers and a hash of memory.
# 3. The conformance vectors of tests/conformance.py, as hol/vm/test/compare.py chooses them, are run by the C VM natively.
# 4. A disk with the HolyC, the files and the vectors on it is put in a TempleOS machine booted from its live CD
#    (templeos/tos.sh), which compiles the HolyC and runs everything, writing what it finds to its serial port.
# 5. Every line has to match: the benchmarks against files.c and their exit status against nfrun's, and every vector's final
#    state against the C's.
#
# Needs qemu-system-x86_64, Python 3 with Pillow, a C compiler, and the TempleOS V5.03 ISO (NF_TOS_ISO, see tos.sh).
set -eu
cd "$(dirname "$0")/.."
B=build/templeos
T=templeos/tos.sh
PARTS="${*:-bench vectors}"
BENCH="sieve matmul fib hash"
mkdir -p $B
fail() { echo "FAIL $*"; exit 1; }

python3 templeos/c2hc.py --check

NFRUN="${NFRUN:-build/nfrun}"
[ -x "$NFRUN" ] || fail "no nfrun at $NFRUN: make tools, or set NFRUN"
cc -O2 -std=c11 -Itools -o build/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
CFLAGS="-std=c11 -O2 -ffp-contract=off"
cc $CFLAGS -Iweb -Itools -o $B/files web/test/files.c web/nfweb.c web/nf_vm.c web/nf_sqrt.c tools/nf_file.c
cc $CFLAGS -Iweb -o $B/vectors web/test/vectors.c web/nf_vm.c web/nf_sqrt.c

files="templeos/NfFloat.HC templeos/NfVm.HC templeos/NfRun.HC templeos/NfVec.HC $B/Run.HC"
{
    echo '// Written by templeos/test.sh: compiles the VM and runs what the test asks for.'
    echo 'Cd("C:/");'
    echo '#include "C:/NfFloat.HC"'
    echo '#include "C:/NfVm.HC"'
    echo '#include "C:/NfRun.HC"'
    echo '#include "C:/NfVec.HC"'
    echo 'NfSay("NF-BEGIN");'
} > $B/Run.HC

if [[ " $PARTS " == *" bench "* ]]; then
    : > $B/bench.want
    : > $B/bench.want.status
    for p in $BENCH; do
        P=$(echo $p | tr a-z A-Z)
        build/nfas bench/programs/$p.nfahr -o $B/$P.NFB
        files="$files $B/$P.NFB"
        # nfrun's limits: fuel 10^9, any code length, 64 MiB of memory, 64 KiB of I/O, 16 capabilities, none allowed, f64.
        line=$(python3 -c "import sys; print('1000000000 18446744073709551615 67108864 65536 16 1', '00' * 16, open(sys.argv[1], 'rb').read().hex())" $B/$P.NFB | $B/files)
        set +e; "$NFRUN" $B/$P.NFB; status=$?; set -e
        echo "$p $line" >> $B/bench.want
        echo "$p $status" >> $B/bench.want.status
        echo "NfRun(\"$P.NFB\",0,NF_RUN_FUEL,\"$p\");" >> $B/Run.HC
    done
fi
if [[ " $PARTS " == *" vectors "* ]]; then
    python3 - <<'EOF'
import sys
sys.path.insert(0, "tests")
import conformance
dirs, rand, loops = conformance.generate(3000, 300, 20261102)  # as hol/vm/test/compare.py
kept = [v for v in dirs + rand + loops if v[0] <= 4 << 20]
open("build/templeos/VECTORS.TXT", "w").write("\n".join(conformance.to_line(v) for v in kept) + "\n")
EOF
    $B/vectors < $B/VECTORS.TXT > $B/vectors.want
    files="$files $B/VECTORS.TXT"
    echo 'NfSay("NF-VECTORS");' >> $B/Run.HC
    echo 'NfVectors("VECTORS.TXT");' >> $B/Run.HC
    echo 'NfSay("NF-VECTORS-END");' >> $B/Run.HC
fi
echo 'NfSay("NF-END");' >> $B/Run.HC

$T stop >/dev/null
$T disk $files >/dev/null
for try in 1 2 3; do
    $T boot
    $T live && break
    $T shot $B/fail.png; $T stop
    [ $try = 3 ] && fail "the CD did not come up as expected: $B/fail.png"
done
$T type '#include "C:/Run.HC";'
$T key ret
$T wait NF-BEGIN 600 || { $T shot $B/fail.png; $T stop; fail "the HolyC did not compile: $B/fail.png"; }
start=$(date +%s)
$T wait NF-END "${NF_TOS_TIMEOUT:-14400}" || { $T shot $B/fail.png; $T stop; fail "no end: $B/fail.png, $B/serial.txt"; }
echo "ran in TempleOS in $(( $(date +%s) - start )) s"
$T shot $B/end.png >/dev/null
$T stop >/dev/null
tr -d '\r' < $B/serial.txt > $B/serial.clean

bad=0
if [[ " $PARTS " == *" bench "* ]]; then
    for p in $BENCH; do
        want=$(grep "^$p " $B/bench.want)
        got=$(grep "^$p " $B/serial.clean || true)
        nfrun_status=$(grep "^$p " $B/bench.want.status | awk '{print $2}')
        halt=$(echo "$got" | awk '{print $4}')
        tos_status=$(( halt % 256 ))
        if [ "$got" = "$want" ] && [ "$nfrun_status" = "$tos_status" ]; then
            echo "PASS $p: halt value $halt, exit status $tos_status as nfrun's; pc, registers and memory as the C VM's"
        else
            echo "FAIL $p"; echo "  TempleOS: $got"; echo "  macOS:    $want (nfrun exit $nfrun_status)"; bad=1
        fi
        grep -i "^$p\.NFB: " $B/serial.clean | sed 's/^/  TempleOS: /' || true
    done
    rm -f $B/bench.want.status
fi
if [[ " $PARTS " == *" vectors "* ]]; then
    sed -n '/^NF-VECTORS$/,/^NF-VECTORS-END$/p' $B/serial.clean | sed '1d;$d' > $B/vectors.got
    n=$(wc -l < $B/vectors.want | tr -d ' ')
    if cmp -s $B/vectors.got $B/vectors.want; then
        echo "PASS all $n conformance vectors end in the same state as the C VM on macOS"
    else
        echo "FAIL vectors: $(wc -l < $B/vectors.got | tr -d ' ') lines for $n"
        diff $B/vectors.got $B/vectors.want | head -10
        bad=1
    fi
fi
exit $bad
