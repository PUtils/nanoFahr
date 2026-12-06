#!/bin/bash
# A TempleOS machine under QEMU, driven without a window: the live CD, a small FAT32 disk for files going in, and the first
# serial port, written to a file, for what comes out. TempleOS is x86-64 only, so on Apple Silicon this is emulation (TCG).
#
#   templeos/tos.sh disk F...     a new disk holding the files F..., in its root
#   templeos/tos.sh boot          start the machine from the CD, with the disk attached
#   templeos/tos.sh live          answer the CD's two questions (install? tour?), mount the disk as C: and make it current
#   templeos/tos.sh type "text"   type at the guest's prompt; key K... sends QEMU key names
#   templeos/tos.sh shot F.png    what is on the screen
#   templeos/tos.sh settle [max] [min]   wait until the screen stops changing
#   templeos/tos.sh wait TEXT [max]      wait until TEXT appears on the serial port
#   templeos/tos.sh stop
#
# The ISO is not in this repository. NF_TOS_ISO names it (default ~/TempleOS-VM/TempleOS.ISO): TempleOS V5.03 from
# templeos.org, checked against its md5sums.txt. Everything this writes is under build/templeos. NF_TOS_VNC=N also serves the
# screen over VNC on 127.0.0.1, display N (port 5900+N), for watching; QEMU's own window on macOS stalls the machine.
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
B="$ROOT/build/templeos"
ISO="${NF_TOS_ISO:-$HOME/TempleOS-VM/TempleOS.ISO}"
DISK="$B/disk.raw"
# The monitor is a pair of named pipes, MON.in and MON.out, rather than a socket: a socket takes one client at a time and,
# polled every two seconds, it was seen to stop accepting any. What QEMU answers is drained into MON.log.
MON="$B/monitor"
PIDF="$B/qemu.pid"
SERIAL="$B/serial.txt"
mkdir -p "$B"

die() { echo "tos.sh: $*" >&2; exit 1; }
running() { [ -f "$PIDF" ] && kill -0 "$(cat "$PIDF")" 2>/dev/null; }
mon() {
    running || die "the machine is not running"
    printf '%s\n' "$*" > "$MON.in"
}

case "${1:-}" in
disk)
    # A raw disk with one FAT32 partition, made by the host. The guest reads it after Mount; nothing is written back.
    shift
    running && die "stop the machine first: a disk the guest has open must not be mounted here"
    rm -f "$DISK"
    mkfile -n 128m "$DISK"
    dev=$(hdiutil attach -nomount -imagekey diskimage-class=CRawDiskImage "$DISK" | head -1 | awk '{print $1}')
    [ -n "$dev" ] || die "could not attach $DISK"
    diskutil partitionDisk "$dev" MBR "MS-DOS FAT32" NFDISK 100% >/dev/null || { hdiutil detach "$dev" >/dev/null; die "partitionDisk failed"; }
    mnt=$(mktemp -d)
    diskutil unmount "${dev}s1" >/dev/null 2>&1
    mount -t msdos "${dev}s1" "$mnt" || { hdiutil detach "$dev" >/dev/null; die "could not mount ${dev}s1"; }
    for f in "$@"; do cp "$f" "$mnt/" || die "could not copy $f"; done
    # macOS leaves its own files on any volume it mounts; the guest has no use for them.
    find "$mnt" \( -name "._*" -o -name ".DS_Store" \) -delete 2>/dev/null
    rm -rf "$mnt/.fseventsd" "$mnt/.Spotlight-V100" "$mnt/.Trashes" 2>/dev/null
    ls "$mnt"
    diskutil unmount "$mnt" >/dev/null 2>&1 || umount "$mnt"
    hdiutil detach "$dev" >/dev/null
    rmdir "$mnt" 2>/dev/null
    ;;
boot)
    [ -f "$ISO" ] || die "no TempleOS ISO at $ISO: set NF_TOS_ISO"
    [ -f "$DISK" ] || die "no $DISK: run tos.sh disk first"
    running && die "already running"
    rm -f "$MON.in" "$MON.out" "$SERIAL"
    mkfifo "$MON.in" "$MON.out"
    # Opened read-write so neither end waits for the other, and kept open for as long as the machine runs.
    (exec 3<>"$MON.in"; cat "$MON.out" > "$MON.log") >/dev/null 2>&1 &
    # One CPU, as TempleOS's own emulator script uses; the serial port to a file.
    qemu-system-x86_64 -m "${NF_TOS_MEM:-1024}" \
        -drive file="$DISK",format=raw,if=ide,index=0 \
        -drive file="$ISO",format=raw,if=ide,index=2,media=cdrom,readonly=on \
        -boot d -display none ${NF_TOS_VNC:+-vnc 127.0.0.1:${NF_TOS_VNC}} -serial file:"$SERIAL" \
        -chardev pipe,id=mon,path="$MON" -mon chardev=mon -pidfile "$PIDF" -daemonize || die "qemu did not start"
    echo "booting (pid $(cat "$PIDF"))"
    ;;
shot)
    out="${2:-$B/screen.png}"
    ppm="$B/.screen.ppm"
    rm -f "$ppm"
    mon "screendump $ppm"
    for _ in $(seq 1 40); do
        [ -s "$ppm" ] && { a=$(wc -c < "$ppm"); sleep 0.15; b=$(wc -c < "$ppm"); [ "$a" = "$b" ] && break; }
        sleep 0.15
    done
    [ -s "$ppm" ] || die "no framebuffer came back"
    sips -s format png "$ppm" --out "$out" >/dev/null 2>&1 || cp "$ppm" "$out"
    echo "$out"
    ;;
settle)
    # Until the screen has held still for three samples running, ignoring the clock in the top row. A keystroke sent while
    # the guest is still busy lands in the wrong prompt, so every step waits for this rather than for a guessed time.
    max="${2:-180}"; min="${3:-10}"
    sleep "$min"
    stable=0; i=0
    while [ $i -lt $(( max / 2 )) ]; do
        "$0" shot "$B/.settle$(( i % 2 )).png" >/dev/null 2>&1
        same=$(python3 -c "
from PIL import Image, ImageChops
try:
    a = Image.open('$B/.settle0.png').convert('L').crop((0, 16, 640, 480))
    b = Image.open('$B/.settle1.png').convert('L').crop((0, 16, 640, 480))
    print('same' if sum(1 for p in ImageChops.difference(a, b).getdata() if p > 24) < 600 else 'busy')
except Exception:
    print('busy')" 2>/dev/null)
        if [ "$same" = same ]; then stable=$(( stable + 1 )); [ $stable -ge 3 ] && exit 0; else stable=0; fi
        sleep 2
        i=$(( i + 1 ))
    done
    echo "tos.sh: the screen did not settle within ${max}s" >&2
    exit 1
    ;;
key)
    shift
    for k in "$@"; do mon "sendkey $k"; sleep 0.08; done
    ;;
type)
    s="${2:-}"
    SQ=$(printf "\047"); DQ=$(printf "\042"); BS=$(printf "\134")
    for (( i=0; i<${#s}; i++ )); do
        c="${s:$i:1}"
        # QEMU takes key names, and a shifted symbol is shift and its key.
        case "$c" in
            " ") k=spc ;; "/") k=slash ;; ".") k=dot ;; ",") k=comma ;; "-") k=minus ;; ";") k=semicolon ;;
            "=") k=equal ;; "[") k=bracket_left ;; "]") k=bracket_right ;; "$SQ") k=apostrophe ;;
            "$DQ") k=shift-apostrophe ;; "$BS") k=backslash ;; "#") k=shift-3 ;; "(") k=shift-9 ;; ")") k=shift-0 ;;
            ":") k=shift-semicolon ;; "_") k=shift-minus ;; "+") k=shift-equal ;; "*") k=shift-8 ;; "&") k=shift-7 ;;
            "<") k=shift-comma ;; ">") k=shift-dot ;; "{") k=shift-bracket_left ;; "}") k=shift-bracket_right ;;
            "|") k=shift-backslash ;; "!") k=shift-1 ;;
            [A-Z]) k="shift-$(echo "$c" | tr 'A-Z' 'a-z')" ;;
            *) k="$c" ;;
        esac
        mon "sendkey $k"
        sleep 0.05
    done
    ;;
live)
    # The CD asks two questions, install to the hard drive and take the tour; no to both. Then Mount: drive letter C, probe,
    # the first device found. The CD does not mount a hard drive by itself.
    "$0" settle 400 60 || exit 1
    "$0" key n; "$0" settle 240 8 || exit 1
    "$0" key n; "$0" settle 180 6 || exit 1
    "$0" key ret; "$0" settle 120 4 || exit 1
    "$0" type 'Mount;'; "$0" key ret; "$0" settle 180 6 || exit 1
    "$0" type 'C'; "$0" key ret; "$0" settle 180 6 || exit 1
    "$0" type 'p'; "$0" settle 240 8 || exit 1
    "$0" type '1'; "$0" key ret; "$0" settle 240 8 || exit 1
    "$0" key ret; "$0" settle 120 4 || exit 1
    # A still screen is not proof: on a loaded host the boot can pause long enough to look finished, and then the answers land
    # in the shell. So the guest says over the serial port that C: is there, which it can only once all of the above worked.
    "$0" type 'U8 *nf_live="NF-LIVE\n";if (Cd("C:/")) while (*nf_live) OutU8(0x3F8,*nf_live++);'
    "$0" key ret
    "$0" wait NF-LIVE 120 || exit 1
    ;;
wait)
    text="${2:?}"; max="${3:-3600}"
    for (( t=0; t<max; t+=5 )); do
        grep -q -- "$text" "$SERIAL" 2>/dev/null && exit 0
        running || die "the machine stopped before $text"
        sleep 5
    done
    die "no $text on the serial port within ${max}s"
    ;;
stop)
    running || { echo "not running"; exit 0; }
    mon "quit" || true
    sleep 1
    running && kill "$(cat "$PIDF")" 2>/dev/null
    rm -f "$PIDF" "$MON.in" "$MON.out"
    echo "stopped"
    ;;
*)
    sed -n '2,15p' "$0"
    exit 2
    ;;
esac
