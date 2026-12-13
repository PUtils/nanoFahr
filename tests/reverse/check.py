#!/usr/bin/env python3
"""Checks nfas's reverse{} encryption without the VM: an independent ChaCha20/Poly1305 (self-checked against
the RFC 8439 vectors) decrypts the ciphertext nfas writes and confirms it is the plaintext twin, the tag
verifies, code outside a region is untouched, and bad source is refused with no file written.

usage: check.py --nfas BIN [--nfas BIN ...]
"""
import argparse
import os
import struct
import subprocess
import sys
import tempfile

# --- ChaCha20 / Poly1305 (RFC 8439), written apart from nfas's C and the logic ---
def _rotl(x, n):
    return ((x << n) | (x >> (32 - n))) & 0xffffffff

def _qr(s, a, b, c, d):
    s[a] = (s[a] + s[b]) & 0xffffffff; s[d] = _rotl(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & 0xffffffff; s[b] = _rotl(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b]) & 0xffffffff; s[d] = _rotl(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & 0xffffffff; s[b] = _rotl(s[b] ^ s[c], 7)

def chacha_block(key, counter, nonce):
    st = ([0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] + list(struct.unpack("<8I", key))
          + [counter & 0xffffffff] + list(struct.unpack("<3I", nonce)))
    x = st[:]
    for _ in range(10):
        _qr(x, 0, 4, 8, 12); _qr(x, 1, 5, 9, 13); _qr(x, 2, 6, 10, 14); _qr(x, 3, 7, 11, 15)
        _qr(x, 0, 5, 10, 15); _qr(x, 1, 6, 11, 12); _qr(x, 2, 7, 8, 13); _qr(x, 3, 4, 9, 14)
    return struct.pack("<16I", *[(x[i] + st[i]) & 0xffffffff for i in range(16)])

def poly1305(key, msg):
    r = int.from_bytes(key[:16], "little") & 0x0ffffffc0ffffffc0ffffffc0fffffff
    s = int.from_bytes(key[16:32], "little")
    p = (1 << 130) - 5
    acc = 0
    for i in range(0, len(msg), 16):
        blk = msg[i:i + 16]
        acc = ((acc + int.from_bytes(blk, "little") + (1 << (8 * len(blk)))) * r) % p
    return ((acc + s) & ((1 << 128) - 1)).to_bytes(16, "little")

# nfas's convention: nonce = region index as LE u32 then zeros; ChaCha20 counter = i DIV 8, offset (i MOD 8)*8;
# Poly1305 one-time key from the reserved counter 0xFFFFFFFF.
def nf_nonce(ridx):
    return struct.pack("<I", ridx) + b"\x00" * 8

def nf_keystream(key, ridx, rlen_instr):
    nonce = nf_nonce(ridx)
    out = b""
    ctr = 0
    while len(out) < rlen_instr * 8:
        out += chacha_block(key, ctr, nonce)
        ctr += 1
    return out[:rlen_instr * 8]

def nf_polykey(key, ridx):
    return chacha_block(key, 0xFFFFFFFF, nf_nonce(ridx))[:32]


def self_check():
    assert chacha_block(bytes(range(32)), 1, bytes([0, 0, 0, 9, 0, 0, 0, 0x4a, 0, 0, 0, 0]))[:16] == \
        bytes.fromhex("10f1e7e4d13b5915500fdd1fa32071c4"), "ChaCha20 RFC vector"
    assert poly1305(bytes.fromhex("85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b"),
                    b"Cryptographic Forum Research Group") == \
        bytes.fromhex("a8061dc1305136c6c22b8baf0c0127a9"), "Poly1305 RFC vector"


def run(nfas):
    def asm(src):
        d = tempfile.mkdtemp()
        i = os.path.join(d, "a.nfahr")
        o = os.path.join(d, "a.nfb")
        open(i, "w").write(src)
        r = subprocess.run([nfas, i, "-o", o], capture_output=True, text=True)
        data = open(o, "rb").read() if r.returncode == 0 and os.path.exists(o) else None
        return r, data

    def code_of(fb):
        magic, ver, n, m, io, c, d, mod = struct.unpack("<IIQQQQQQ", fb[:56])
        if ver == 1:
            off = 56 + 4 * c
            return ver, n, c, 0, 0, fb[off:off + 8 * n], fb[off + 8 * n:off + 8 * n + d]
        rc, kc = struct.unpack("<QQ", fb[56:72])
        roff = 72 + 4 * c
        code_off = roff + 48 * rc + 24 * kc
        return ver, n, c, rc, kc, fb[code_off:code_off + 8 * n], fb[code_off + 8 * n:code_off + 8 * n + d]

    fails = []
    def want(cond, label):
        print(("  ok   " if cond else "  FAIL ") + label)
        if not cond:
            fails.append(label)

    K0 = bytes(range(100, 132))
    K1 = bytes([2] * 32)
    PROG = (".code\na0:\nli r1, 1\nli r2, 2\nmid:\nli r3, 3\nli r4, 4\n"
            "b0:\nli r5, 5\nli r6, 6\nendb:\n")
    _, plain = asm(PROG)
    _, _, _, _, _, pcode, _ = code_of(plain)

    # one region covering the whole code, inline hex key
    _, enc = asm(PROG + f".keyslot 0, literal, hex:{K0.hex()}\n.reverse 0, a0, endb\n")
    assert enc is not None
    ver, n, c, rc, kc, ecode, data = code_of(enc)
    roff = 72 + 4 * c
    start, end, slot = struct.unpack("<QQQ", enc[roff:roff + 24])
    tag = enc[roff + 24:roff + 40]
    reserved = struct.unpack("<Q", enc[roff + 40:roff + 48])[0]
    prov, aoff, alen = struct.unpack("<QQQ", enc[roff + 48:roff + 72])
    print("whole-code region (inline hex key):")
    want(ver == 2 and rc == 1 and kc == 1, "writes version 2 with one region, one key")
    want(reserved == 0 and prov == 0, "reserved zero, provider literal (0)")
    want(data[aoff:aoff + alen] == K0, "literal key stored in data")
    cipher = ecode[start * 8:end * 8]
    dec = bytes(a ^ b for a, b in zip(cipher, nf_keystream(K0, 0, end - start)))
    want(dec == pcode[start * 8:end * 8], "ciphertext decrypts to the plaintext twin")
    want(cipher != pcode[start * 8:end * 8], "ciphertext differs from plaintext")
    want(poly1305(nf_polykey(K0, 0), cipher) == tag, "Poly1305 tag verifies")

    # two regions with a gap, second key from a file
    kd = tempfile.mkdtemp()
    kf = os.path.join(kd, "k1.bin")
    open(kf, "wb").write(K1)
    _, enc = asm(PROG + f".keyslot 0, literal, hex:{K0.hex()}\n.keyslot 1, literal, {kf}\n"
                        ".reverse 0, a0, mid\n.reverse 1, b0, endb\n")
    assert enc is not None
    ver, n, c, rc, kc, ecode, data = code_of(enc)
    print("two regions + gap (second key from a file):")
    want(rc == 2 and kc == 2, "two regions, two keys")
    decA = bytes(a ^ b for a, b in zip(ecode[0:16], nf_keystream(K0, 0, 2)))
    decB = bytes(a ^ b for a, b in zip(ecode[32:48], nf_keystream(K1, 1, 2)))
    want(decA == pcode[0:16], "region 0 (nonce 0, key file inline) decrypts")
    want(decB == pcode[32:48], "region 1 (nonce 1, key from file) decrypts")
    want(ecode[16:32] == pcode[16:32], "code between regions is untouched")

    # bad source: refused, and no file written
    print("bad source is refused, writing no file:")
    for extra, label in [
        (f".keyslot 0, literal, hex:{K0.hex()}\n.reverse 0, a0, b0\n.reverse 0, mid, endb\n", "overlapping regions"),
        (f".keyslot 0, literal, hex:{K0.hex()}\n.reverse 0, a0, 99\n", "region past the code"),
        (".reverse 0, a0, mid\n", "region names an undeclared slot"),
        (".keyslot 0, env, FOO\n", "provider not yet supported"),
        (".keyslot 0, literal, hex:ABCD\n", "short hex key"),
        (f".keyslot 1, literal, hex:{K0.hex()}\n", "slot out of order"),
    ]:
        r, out = asm(PROG + extra)
        want(r.returncode != 0 and out is None, label)

    return fails


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nfas", action="append", required=True)
    args = ap.parse_args()
    self_check()
    fails = []
    for nfas in args.nfas:
        print(f"== {nfas} ==")
        fails += run(nfas)
    if fails:
        print(f"\nreverse: {len(fails)} FAIL")
        sys.exit(1)
    print("\nreverse: nfas encrypts and tags regions as the format and conventions say")


if __name__ == "__main__":
    main()
