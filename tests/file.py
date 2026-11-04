#!/usr/bin/env python3
"""Checks the loader in C against parse in theories/File.v, on files a hostile author might
write as well as valid ones. Fails if any expected outcome stops being reached, so it cannot
pass by generating only files that are rejected early.

usage: file.py --ref BIN --vm BIN [--vm BIN ...]
"""

import argparse
import random
import struct
import subprocess
import sys

MAGIC = 0x4841464E
HUGE = 2**64 - 1
LIMITS = (4096, 4096, 4096, 64, 3)

# How many vectors must reach each parse code, and the grant outcomes.
MIN_EACH_CODE = 25
MIN_GRANTED = 200
MIN_DENIED = 100


def build(n, m, io, caps, code, data, magic=MAGIC, version=1, count=None, data_len=None, modules=0):
    head = struct.pack("<IIQQQQQQ", magic, version, n, m, io,
                       len(caps) if count is None else count,
                       len(data) if data_len is None else data_len, modules)
    return head + b"".join(struct.pack("<I", c) for c in caps) + code + data


def valid(rng):
    count = rng.randrange(8)
    caps = sorted(rng.sample(range(32), count))
    n = rng.randrange(8)
    code = rng.randbytes(8 * n)
    data = rng.randbytes(rng.randrange(24))
    m = len(data) + rng.randrange(24)
    return build(n, m, rng.randrange(64), caps, code, data, modules=rng.choice([0, 0, 0, 1, 2, 3, 4, 2**63]))


def mutate(rng, f):
    f = bytearray(f)
    kind = rng.randrange(6)
    if kind == 0 and f:
        f[rng.randrange(len(f))] ^= 1 << rng.randrange(8)
    elif kind == 1:
        del f[rng.randrange(len(f) + 1):]
    elif kind == 2:
        f += rng.randbytes(rng.randrange(1, 9))
    elif kind == 3 and len(f) >= 56:
        # A size field set to something chosen to wrap, or to be just out of range.
        at = rng.choice([8, 16, 24, 32, 40, 48])
        value = rng.choice([HUGE, 2**63, 2**62, 2**61, 2**60, 2**64 - 8, 2**64 - 48, 4097, 65])
        f[at:at + 8] = struct.pack("<Q", value)
    elif kind == 4 and len(f) >= 64:
        # A byte in the capability list, which breaks the ordering.
        f[56 + rng.randrange(4)] = rng.randrange(256)
    elif kind == 5:
        at = rng.randrange(len(f) + 1)
        f[at:at] = rng.randbytes(4)
    return bytes(f)


def directed():
    ok = build(1, 8, 4, [1, 3], b"\x01" + b"\0" * 7, b"abcd")
    wrap_n = 2**61             # 8 * n wraps to 0
    wrap_c = 2**62             # 4 * c wraps to 0
    big = (HUGE, HUGE, HUGE, HUGE, HUGE)
    return [
        (LIMITS, ok),
        (LIMITS, b""),
        (LIMITS, ok[:55]),
        (LIMITS, ok[:56]),
        (LIMITS, ok[:-1]),
        (LIMITS, ok + b"\0"),
        (LIMITS, build(0, 0, 0, [], b"", b"")),                    # the smallest valid file
        (LIMITS, build(0, 0, 0, [], b"", b"", magic=MAGIC + 1)),
        (LIMITS, build(0, 0, 0, [], b"", b"", version=2)),
        (LIMITS, build(0, 0, 0, [], b"", b"", version=0)),
        (LIMITS, build(0, 4, 0, [], b"", b"abcde")),               # more data than memory
        (LIMITS, build(0, 5, 0, [], b"", b"abcde")),               # exactly as much
        (LIMITS, build(0, 0, 0, [2, 2], b"", b"")),                # duplicate
        (LIMITS, build(0, 0, 0, [3, 2], b"", b"")),                # out of order
        (LIMITS, build(0, 0, 0, [2, 3], b"", b"")),
        (LIMITS, build(0, 0, 0, [2**32 - 2, 2**32 - 1], b"", b"")),  # the top of the range
        (LIMITS, build(4096, 0, 0, [], b"\0" * 8 * 4096, b"")),    # exactly at each limit
        (LIMITS, build(4097, 0, 0, [], b"\0" * 8 * 4097, b"")),
        (LIMITS, build(0, 4096, 0, [], b"", b"")),
        (LIMITS, build(0, 4097, 0, [], b"", b"")),
        (LIMITS, build(0, 0, 4096, [], b"", b"")),
        (LIMITS, build(0, 0, 4097, [], b"", b"")),
        (LIMITS, build(0, 0, 0, list(range(64)), b"", b"")),
        (LIMITS, build(0, 0, 0, list(range(65)), b"", b"")),
        # Sizes whose multiplication would wrap to fit an empty file. Each must be refused
        # for its length even with limits that let the size through.
        (big, build(wrap_n, 0, 0, [], b"", b"")),
        (big, build(wrap_n + 1, 0, 0, [], b"", b"")),
        (big, build(0, 0, 0, [], b"", b"", count=wrap_c)),
        (big, build(0, 0, 0, [], b"", b"", count=wrap_c + 1)),
        (big, build(wrap_n, HUGE, 0, [], b"", b"", count=wrap_c, data_len=HUGE)),
        (big, build(0, HUGE, 0, [], b"", b"", data_len=HUGE)),
        (big, build(0, HUGE, 0, [], b"", b"", data_len=2**64 - 56)),
        (LIMITS, build(0, 0, 0, [], b"", b"", modules=3)),         # all that is allowed
        (LIMITS, build(0, 0, 0, [], b"", b"", modules=4)),         # one it is not
        (LIMITS, build(0, 0, 0, [], b"", b"", modules=7)),
        (LIMITS[:4] + (1,), build(0, 0, 0, [], b"", b"", modules=2)),
        (LIMITS[:4] + (0,), build(0, 0, 0, [], b"", b"", modules=1)),
        (LIMITS[:4] + (0,), build(0, 0, 0, [], b"", b"")),
    ]


def allow_table(rng, f):
    """A table that often does and often does not cover what a file asks for."""
    size = rng.choice([0, 1, 4, 16, 32, 40])
    table = bytearray(rng.choice([0, 1, 1, 1, 255]) for _ in range(size))
    if rng.randrange(2):
        table = bytearray(rng.choice([1, 255]) for _ in range(size))
    return bytes(table)


def line(lim, allow, f):
    return " ".join(map(str, lim)) + f" {allow.hex() or '-'} {f.hex() or '-'}"


def run(binary, args, lines):
    done = subprocess.run([binary, *args], input="\n".join(lines) + "\n", capture_output=True, text=True)
    if done.returncode != 0:
        raise SystemExit(f"FAIL {binary} exited {done.returncode}\n{done.stderr[:1000]}")
    return done.stdout.splitlines()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", required=True)
    ap.add_argument("--vm", action="append", required=True)
    ap.add_argument("--seed", type=int, default=20261103)
    ap.add_argument("--count", type=int, default=6000)
    args = ap.parse_args()

    rng = random.Random(args.seed)
    vectors = [(lim, rng.choice([b"", b"\1" * 40]), f) for lim, f in directed()]
    for _ in range(args.count):
        f = valid(rng)
        for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
            f = mutate(rng, f)
        vectors.append((LIMITS, allow_table(rng, f), f))
    # A sample with limits small enough to matter.
    for _ in range(args.count // 10):
        lim = tuple(rng.randrange(16) for _ in range(4)) + (rng.randrange(4),)
        f = valid(rng)
        vectors.append((lim, allow_table(rng, f), f))
    lines = [line(*v) for v in vectors]

    want = run(args.ref, ["--file"], lines)
    if len(want) != len(lines):
        print(f"FAIL the specification answered {len(want)} of {len(lines)}")
        return 1
    for vm in args.vm:
        got = run(vm, [], lines)
        if len(got) != len(want):
            print(f"FAIL {vm}: {len(got)} lines, expected {len(want)}")
            return 1
        for i, (g, w) in enumerate(zip(got, want)):
            if g != w:
                print(f"FAIL {vm}: first difference at vector {i}\n  {lines[i][:300]}\n  got  {g[:300]}\n  want {w[:300]}")
                return 1

    codes = {}
    granted = denied = 0
    for w in want:
        parts = w.split()
        codes[parts[0]] = codes.get(parts[0], 0) + 1
        if parts[0] == "0":
            if parts[9] == "0":
                granted += 1
            else:
                denied += 1
    for code in "012345679":
        if codes.get(code, 0) < MIN_EACH_CODE:
            print(f"FAIL coverage: code {code} reached {codes.get(code, 0)} times, want {MIN_EACH_CODE}")
            return 1
    if granted < MIN_GRANTED or denied < MIN_DENIED:
        print(f"FAIL coverage: {granted} granted and {denied} denied")
        return 1

    # The wrap vectors, stated outright: the oracle is the specification, and this says the
    # specification does what it was written to do.
    for lim, f in directed():
        if len(f) == 56 and lim[0] == HUGE:
            i = lines.index(line(lim, b"\1" * 40, f)) if line(lim, b"\1" * 40, f) in lines else lines.index(line(lim, b"", f))
            if want[i].split()[0] == "0" and struct.unpack("<Q", f[8:16])[0] != 0:
                print(f"FAIL a wrapping size was accepted: {f.hex()}")
                return 1

    print(f"PASS file: {len(lines)} vectors agree on {len(args.vm)} builds, codes {sorted(codes.items())}, {granted} granted, {denied} denied")
    return 0


if __name__ == "__main__":
    sys.exit(main())
