#!/usr/bin/env python3
"""Checks nfcrypt, the crypt lowering pass, against the crypt emit frc actually writes.

frc's emit (pinned on the compiler side by tests/check_crypt.py) is register-keyed and the
certificate TRAILS the body: a crypt region opens with `#@crypt NAME`, then the branchless body op,
then one `#@secret rK LO..HI` line per secret register, then `#@endcrypt result=rK`. nfcrypt must
therefore buffer the region, read the trailing cert, and only then lower each secret op to a host
CAP_FHE call. These tests feed it that exact shape and check:

- the one branchless op frc lowers (+ && || ^, spelled add/and/or/xor) becomes a host ADD / BIN call
  at the result's width, even though it appears BEFORE the #@secret lines that mark its registers
  secret (the buffering is what makes that possible);
- the two ranged operands become INPUT_SECRET calls carrying their slot index (ascending register
  order, result excluded), and the result register is REVEALed, bracketed by REGION_BEGIN / REGION_END;
- a public op in the region body is left native (the cert's secret set is the discriminator);
- the lowered program assembles under nfas.

Decrypt-level checking of the lowered circuit is left to build/nfrun-fhe; here the bar is the host-call
shape and that it assembles. usage: check.py --nfcrypt BIN --nfas BIN
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile

# opcodes (r1 bits 56..63) and BIN sub-selectors (bits 40..47), mirroring tools/nfcrypt.c.
OP_REGION_BEGIN, OP_CONST, OP_INPUT_SECRET, OP_ADD, OP_MULCONST, OP_BIN, OP_PBS, OP_SELECT, \
    OP_REVEAL, OP_REGION_END = range(10)
BIN_SUB, BIN_MUL, BIN_AND, BIN_OR, BIN_XOR, BIN_SHL, BIN_SHR, BIN_LTU, BIN_EQ = range(9)

# The four secret binary ops frc lowers today, with the host call each must become. frc spells
# bitwise and/or/xor as && / || / ^; the oblivious NTL it emits spells them and/or/xor.
OPS = [("add", OP_ADD, 0), ("and", OP_BIN, BIN_AND), ("or", OP_BIN, BIN_OR), ("xor", OP_BIN, BIN_XOR)]

# A region whose result is `r12 = r6 <op> r7` of two 0..256 (u8) secret operands, result 0..512 (u16,
# the summed bound). The cert trails the body, exactly as frc writes it.
def region(mnem, extra_body=""):
    body = f"    {mnem} r12, r6, r7"
    if extra_body:
        body = extra_body + "\n" + body
    return "\n".join([
        ".code", "f:",
        "#@crypt guard",
        body,
        "#@secret r6 0..256",
        "#@secret r7 0..256",
        "#@secret r12 0..512",
        "#@endcrypt result=r12",
        "done:", "",
    ])


def lower(nfcrypt, src):
    d = tempfile.mkdtemp()
    i = os.path.join(d, "a.nfahr")
    open(i, "w").write(src)
    return subprocess.run([nfcrypt, i], capture_output=True, text=True)


def assembles(nfas, lowered):
    d = tempfile.mkdtemp()
    i = os.path.join(d, "a.nfahr")
    o = os.path.join(d, "a.nfb")
    open(i, "w").write(lowered)
    r = subprocess.run([nfas, i, "-o", o], capture_output=True, text=True)
    return r.returncode == 0 and os.path.exists(o), r


# The pass builds each host call's control word as `li r12, FIXED` (then shl 40), where
# FIXED = op<<16 | wc<<8 | sub. Walk the lowered text into the ordered host calls, decoding op/wc/sub
# from that seed so the test reads the ABI the host sees, not just the human comment.
def host_calls(text):
    lines = text.splitlines()
    calls = []
    for idx, ln in enumerate(lines):
        m = re.search(r";\s*->\s*host\s+(\S+)", ln)
        if not m:
            continue
        label = m.group(1)
        fixed = None
        for j in range(idx + 1, min(idx + 4, len(lines))):
            mm = re.search(r"\bli\s+r12,\s*(\d+)", lines[j])
            if mm:
                fixed = int(mm.group(1))
                break
        if fixed is None:
            calls.append((label, None, None, None))
        else:
            calls.append((label, fixed >> 16, (fixed >> 8) & 0xff, fixed & 0xff))
    return calls


def is_instr(text, mnem_operands):
    """True if a bare instruction line (not a comment) matches `mnem_operands` exactly, spaces aside."""
    want = re.sub(r"\s+", " ", mnem_operands).strip()
    for ln in text.splitlines():
        s = ln.strip()
        if s.startswith(("#", ";")):
            continue
        if re.sub(r"\s+", " ", s) == want:
            return True
    return False


def run(nfcrypt, nfas):
    fails = []

    def want(cond, label):
        print(("  ok   " if cond else "  FAIL ") + label)
        if not cond:
            fails.append(label)

    for mnem, op, sub in OPS:
        print(f"secret {mnem} of two ranged operands:")
        r = lower(nfcrypt, region(mnem))
        want(r.returncode == 0, f"{mnem}: nfcrypt lowers it")
        if r.returncode != 0:
            continue
        out = r.stdout

        # The body op is lowered, not passed through native — even though it precedes the cert lines.
        want(not is_instr(out, f"{mnem} r12, r6, r7"), f"{mnem}: the native op is gone (lowered)")

        labels = [c[0] for c in host_calls(out)]
        want(labels == ["REGION_BEGIN", "INPUT_SECRET", "INPUT_SECRET",
                        "ADD" if op == OP_ADD else "BIN", "REVEAL", "REGION_END"],
             f"{mnem}: host-call order REGION_BEGIN, 2x INPUT_SECRET, op, REVEAL, REGION_END")

        calls = {c[0]: c[1:] for c in host_calls(out)}  # last of a repeated label; INPUT_SECRET checked below
        want(calls.get("REGION_BEGIN") == (OP_REGION_BEGIN, 1, 0), f"{mnem}: REGION_BEGIN control word")
        opc = calls.get("ADD" if op == OP_ADD else "BIN")
        want(opc == (op, 2, sub), f"{mnem}: op lowered as (op={op}, wc=2 u16 result, sub={sub})")
        want(calls.get("REVEAL") == (OP_REVEAL, 2, 0), f"{mnem}: REVEAL at the result width (u16)")
        want(calls.get("REGION_END") == (OP_REGION_END, 1, 0), f"{mnem}: REGION_END control word")

        # Each ranged operand becomes an INPUT_SECRET carrying its slot (ascending register order,
        # result excluded); the result register is produced, never an input.
        want("INPUT_SECRET slot=0 -> r6" in out, f"{mnem}: r6 is input slot 0")
        want("INPUT_SECRET slot=1 -> r7" in out, f"{mnem}: r7 is input slot 1")
        want(not re.search(r"INPUT_SECRET slot=\d+ -> r12", out), f"{mnem}: the result r12 is not an input")
        in_secret_wc = [c[2] for c in host_calls(out) if c[0] == "INPUT_SECRET"]
        want(in_secret_wc == [1, 1], f"{mnem}: both inputs loaded at their u8 width")

        ok, ar = assembles(nfas, out)
        want(ok, f"{mnem}: the lowered program assembles under nfas")
        if not ok:
            print("    nfas said:", ar.stderr.strip() or ar.stdout.strip())

    # Scope rider: a public op in the body (its destination is not in the cert secret set) stays
    # native, so public control flow around the secret op is never turned into a host call.
    print("public op in the region body stays native:")
    r = lower(nfcrypt, region("add", extra_body="    add r3, r4, r5"))
    want(r.returncode == 0 and is_instr(r.stdout, "add r3, r4, r5"),
         "the public add r3, r4, r5 is left untouched")
    want(r.returncode == 0 and not is_instr(r.stdout, "add r12, r6, r7"),
         "the secret add is still lowered alongside it")

    # The slot is keyed to the REGISTER NUMBER, not the #@secret line position. frc's crypt_end prints
    # a line per live secret register in register order, which today == declaration order, so feed the
    # cert lines in the OPPOSITE order and confirm the slots still follow register number (r6 -> 0,
    # r7 -> 1). Line-position keying would mislabel this; the key-holder pre-loads by slot, so a
    # mislabel is a silent wrong-secret bug.
    print("slot is keyed to register number, not #@secret line order:")
    reordered = "\n".join([
        ".code", "f:",
        "#@crypt guard",
        "    add r12, r6, r7",
        "#@secret r7 0..256",       # r7's line FIRST
        "#@secret r6 0..256",       # r6's line second
        "#@secret r12 0..512",
        "#@endcrypt result=r12",
        "done:", "",
    ])
    r = lower(nfcrypt, reordered)
    want(r.returncode == 0 and "INPUT_SECRET slot=0 -> r6" in r.stdout,
         "r6 is still slot 0 though its #@secret line comes second")
    want(r.returncode == 0 and "INPUT_SECRET slot=1 -> r7" in r.stdout,
         "r7 is still slot 1 though its #@secret line comes first")

    return fails


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nfcrypt", required=True)
    ap.add_argument("--nfas", required=True)
    args = ap.parse_args()
    print(f"== {args.nfcrypt} | {args.nfas} ==")
    fails = run(args.nfcrypt, args.nfas)
    if fails:
        print(f"\ncrypt: {len(fails)} FAIL")
        sys.exit(1)
    print("\ncrypt: nfcrypt lowers frc's register-keyed crypt emit to host CAP_FHE calls, and it assembles")


if __name__ == "__main__":
    main()
