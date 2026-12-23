#!/bin/sh
# run.sh for RV64: runs the four benchmarks' RISC-V translations, the machine code *_compiled_correct_riscv are about, against nfrun:
# the same output, message and exit status at every fuel from 0 to 300, at fuels across the whole run, and when the file is refused.
# nfrun runs here and its results are recorded; the translations are built and run in a riscv64 Alpine Linux guest under
# qemu-system-riscv64, which compares them with the recorded results. From the repository root, after hol/vm/compiled and
# hol/tr/pan/compiled are built.
#
# Needs qemu-system-riscv64, expect, python3, and an Alpine riscv64 ISO (alpine-standard-<version>-riscv64.iso from
# https://dl-cdn.alpinelinux.org/alpine/<branch>/releases/riscv64/), given as ALPINE_ISO. The guest boots the ISO's kernel directly
# and installs gcc and musl-dev from Alpine's package mirror, so it needs the network. ALPINE_REPO overrides the mirror
# (default: the ISO's branch on dl-cdn.alpinelinux.org).
set -e
D=hol/tr/pan/compiled
B=build/tr
R=$B/riscv
[ -n "$ALPINE_ISO" ] && [ -f "$ALPINE_ISO" ] || { echo "FAIL: set ALPINE_ISO to an Alpine riscv64 ISO"; exit 1; }
for t in qemu-system-riscv64 expect python3; do command -v $t > /dev/null || { echo "FAIL: $t is missing"; exit 1; }; done
ISO=$(cd "$(dirname "$ALPINE_ISO")" && pwd)/$(basename "$ALPINE_ISO")
VER=$(basename "$ISO" | sed -n 's/^alpine-[a-z]*-\([0-9]*\.[0-9]*\)\..*-riscv64\.iso$/\1/p')
REPO=${ALPINE_REPO:-https://dl-cdn.alpinelinux.org/alpine/v$VER/main}
# The guest's DNS through QEMU's user network is unreliable here, so the mirror's address is looked up on this side and given to
# the guest in /etc/hosts.
RHOST=$(echo "$REPO" | sed 's#^[a-z]*://\([^/:]*\).*#\1#')
RADDR=$(python3 -c 'import socket, sys; print(socket.gethostbyname(sys.argv[1]))' "$RHOST")
rm -rf $R; mkdir -p $R/share/exp $R/boot
cc -O2 -std=c11 -Itools -o $B/nfas tools/nfas.c tools/nf_file.c tools/nf_crypto.c
cc -O2 -std=c11 -o $B/nfrun hol/vm/compiled/nfrun_compiled.S hol/vm/rt/nfrt.c

# The runs, one argument list per line, as run_x64.sh makes them.
{ i=0; while [ $i -le 300 ]; do echo "--fuel $i"; i=$((i + 1)); done
  for f in 65535 262149 262150 1000003 7654321 50000017 123456789; do echo "--fuel $f"; done
  echo ""; echo "--max-mem 65535"; echo "--max-io 0"; } > $R/share/runs
PROGS="sieve matmul fib hash"
# nfrun runs on the file by the name the guest uses, as its messages name the file.
NFRUN=$(pwd)/$B/nfrun
for p in $PROGS; do
  $B/nfas bench/programs/$p.nfahr -o $R/share/$p.nfb
  cmp $R/share/$p.nfb $D/$p.nfb || { echo "FAIL $p: its compile theory's bytes are not what nfas gives"; exit 1; }
  cp $D/${p}_compiled_riscv.S $R/share/
  k=0
  while IFS= read -r args; do
    s=0; (cd $R/share && "$NFRUN" $args $p.nfb > exp/$p.$k.out 2>&1) || s=$?
    echo $s > $R/share/exp/$p.$k.status
    k=$((k + 1))
  done < $R/share/runs
done
cp hol/vm/rt/nfrt.c $R/share/

# What the guest runs: build each translation, then every run, compared with nfrun's recorded output and status.
cat > $R/share/guest.sh <<EOF
set -e
for p in $PROGS; do
  gcc -O2 -std=c11 -o \$p \${p}_compiled_riscv.S nfrt.c
  k=0; n=0
  while IFS= read -r args; do
    s=0; ./\$p \$args \$p.nfb > got 2>&1 || s=\$?
    [ "\$s" = "\$(cat exp/\$p.\$k.status)" ] && cmp -s got exp/\$p.\$k.out ||
      { echo "FAIL \$p \$args: nfrun \$(cat exp/\$p.\$k.status) \$(cat exp/\$p.\$k.out), translated \$s \$(cat got)"; exit 1; }
    k=\$((k + 1)); n=\$((n + 1))
  done < runs
  echo "PASS \$p: the RV64 translation and nfrun agree on \$n runs"
done
echo "GUEST""-DONE"
EOF
(cd $R/share && tar -cf ../share.tar .)

# The guest's kernel and initramfs, from the ISO; the kernel is gzipped, and QEMU's -kernel wants it plain.
tar -xf "$ISO" -C $R/boot boot/vmlinuz-lts boot/initramfs-lts
gunzip -c $R/boot/boot/vmlinuz-lts > $R/boot/Image

PORT=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
python3 -m http.server --bind 127.0.0.1 --directory $R $PORT > $R/http.log 2>&1 &
HTTP=$!
trap 'kill $HTTP 2> /dev/null || true' EXIT

cat > $R/guest.exp <<EOF
set timeout 1800
spawn qemu-system-riscv64 -M virt -m 2G -smp 4 -nographic -kernel $R/boot/Image -initrd $R/boot/boot/initramfs-lts \
  -append "console=ttyS0 modules=loop,squashfs,sd-mod alpine_dev=vda:iso9660 modloop=/boot/modloop-lts" \
  -drive file=$ISO,if=none,format=raw,id=cd,readonly=on -device virtio-blk-device,drive=cd \
  -netdev user,id=n0 -device virtio-net-device,netdev=n0
expect "login:"
send "root\r"
expect "# "
send "ip link set eth0 up && udhcpc -q -i eth0 && echo $RADDR $RHOST >> /etc/hosts && echo $REPO > /etc/apk/repositories && (apk update -q --no-progress || (sleep 5; apk update -q --no-progress)) && apk add -q --no-progress gcc musl-dev && mkdir -p /w && cd /w && wget -q -O - http://10.0.2.2:$PORT/share.tar | tar -xf - && sh guest.sh; echo GUEST-EXIT-\\\$((6*7))\r"
expect {
  "GUEST-EXIT-42" {}
  timeout { puts "\nFAIL: the guest did not finish"; exit 1 }
  eof { puts "\nFAIL: QEMU stopped before the guest finished"; exit 1 }
}
expect "# "
send "poweroff\r"
expect eof
EOF
expect $R/guest.exp > $R/guest.log 2>&1 || true
tr -d '\r' < $R/guest.log | grep -a -E "^(PASS|FAIL)" | grep -v "echo" || true
tr -d '\r' < $R/guest.log | grep -a -q "^GUEST-DONE" || { echo "FAIL: see $R/guest.log"; exit 1; }
