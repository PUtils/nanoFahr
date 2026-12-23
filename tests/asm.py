#!/usr/bin/env python3
"""Checks the assembler and the runner on the compiled binaries.

- encoding: every instruction form, with an encoder written apart from nfas from the table
  in hol/machineScript.sml
- labels, data and capabilities end up where the format says
- bad source is refused with a message, and writes no file
- the example programs print what they should, and a file is refused without --allow

usage: asm.py --nfas BIN [--nfas BIN ...] --nfrun BIN [--nfrun BIN ...]
"""

import argparse
import os
import random
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALU = {"add": 16, "sub": 17, "mul": 18, "and": 19, "or": 20, "xor": 21, "shl": 22, "shr": 23,
       "ltu": 24, "eq": 25, "divu": 26, "remu": 27, "slt": 28, "sra": 29, "divs": 30, "rems": 31,
       "mulhu": 80, "cadd": 81, "csub": 82, "cmul": 83}
EXT = {"sext8": 4, "sext16": 5, "sext32": 6, "zext32": 7}
FLOAT3 = {"fadd": 96, "fsub": 97, "fmul": 98, "fdiv": 99, "flt": 100, "fle": 101, "feq": 102}
FLOAT2 = {"fsqrt": 104, "itof": 105, "ftoi": 106, "ftos": 107, "stof": 108}
MEM = {"load8": 32, "load64": 33, "store8": 34, "store64": 35,
       "load16": 36, "load32": 37, "store16": 38, "store32": 39}

PRIMES = [p for p in range(2, 100) if all(p % d for d in range(2, p))]


def ins(op, a=0, b=0, c=0, imm=0):
    return struct.pack("<BBBBI", op, a, b, c, imm & 0xFFFFFFFF)


def expect_file(code, m=0, io=0, caps=(), data=b"", modules=0):
    return (struct.pack("<IIQQQQQQ", 0x4841464E, 1, len(code) // 8, m, io, len(caps), len(data), modules)
            + b"".join(struct.pack("<I", c) for c in caps) + code + data)


def random_instruction(rng):
    """Returns source text and the bytes it must become."""
    r = lambda: rng.randrange(16)
    a, b, c = r(), r(), r()
    imm = rng.choice([0, 1, -1, 2**31 - 1, -2**31, rng.randrange(-2**31, 2**31)])
    target = rng.choice([0, 1, 2**32 - 1, rng.randrange(2**32)])
    kind = rng.randrange(9)
    if kind == 0:
        return f"halt r{a}", ins(1, a)
    if kind == 1:
        return f"li r{a}, {imm}", ins(2, a, imm=imm)
    if kind == 2:
        return f"mov r{a}, r{b}", ins(3, a, b)
    if kind == 3:
        name = rng.choice(sorted(ALU))
        return f"{name} r{a}, r{b}, r{c}", ins(ALU[name], a, b, c)
    if kind == 4:
        name = rng.choice(sorted(MEM))
        return f"{name} r{a}, r{b}, {imm}", ins(MEM[name], a, b, imm=imm)
    if kind == 5:
        return f"jmp {target}", ins(48, imm=target)
    if kind == 6:
        return f"bnz r{a}, {target}", ins(49, a, imm=target)
    if kind == 7:
        return f"jal r{a}, 0x{target:x}", ins(50, a, imm=target)
    return f"jr r{a}", ins(51, a)


class Tools:
    def __init__(self, nfas, nfrun, work):
        self.nfas, self.nfrun, self.work = nfas, nfrun, work

    def assemble(self, source):
        src = os.path.join(self.work, "t.nfahr")
        out = os.path.join(self.work, "t.nfb")
        if os.path.exists(out):
            os.remove(out)
        with open(src, "w") as f:
            f.write(source)
        done = subprocess.run([self.nfas, src, "-o", out], capture_output=True, text=True)
        written = None
        if os.path.exists(out):
            with open(out, "rb") as f:
                written = f.read()
        return done.returncode, done.stderr, written

    def run_file(self, path, *flags, stdin=b""):
        return subprocess.run([self.nfrun, *flags, path], input=stdin, capture_output=True)


def check_encoding(t, rng):
    for _ in range(40):
        lines = [random_instruction(rng) for _ in range(rng.randrange(1, 60))]
        source = "\n".join("    " + text for text, _ in lines) + "\n"
        code, err, out = t.assemble(source)
        want = expect_file(b"".join(b for _, b in lines))
        if code != 0 or out != want:
            raise SystemExit(f"FAIL encoding: exit {code} {err}\n{source[:800]}")
    # Every mnemonic at least once, so a random run cannot miss one.
    for name, op in {**ALU}.items():
        code, _, out = t.assemble(f"{name} r1, r2, r3\n")
        if code != 0 or out != expect_file(ins(op, 1, 2, 3)):
            raise SystemExit(f"FAIL encoding of {name}")
    for name, op in EXT.items():
        code, _, out = t.assemble(f"{name} r1, r2\n")
        if code != 0 or out != expect_file(ins(op, 1, 2)):
            raise SystemExit(f"FAIL encoding of {name}")
    code, _, out = t.assemble("sel r1, r2, r3, r15\n")
    if code != 0 or out != expect_file(ins(40, 1, 2, 3, imm=15)):
        raise SystemExit("FAIL encoding of sel")
    for name, op in MEM.items():
        code, _, out = t.assemble(f"{name} r1, r2, -4\n")
        if code != 0 or out != expect_file(ins(op, 1, 2, imm=-4)):
            raise SystemExit(f"FAIL encoding of {name}")


def check_layout(t):
    source = """
        .mem 32
        .io 8
        .data
one:    .byte 1, 255
two:    .ascii "a;b#\\n"   ; a comment after a string containing both comment marks
three:  .quad 0x0102030405060708
        .zero 2
four:
        .code
start:  li r1, three       ; data label: a byte address
back:   jmp fwd            ; code label: an instruction index, forward
fwd:    bnz r1, back
        hostio 9
        host 2
        host 9
        halt r0
"""
    data = bytes([1, 255]) + b"a;b#\n" + struct.pack("<Q", 0x0102030405060708) + b"\0\0"
    code = (ins(2, 1, imm=7) + ins(48, imm=2) + ins(49, 1, imm=1)
            + ins(65, imm=9) + ins(64, imm=2) + ins(64, imm=9) + ins(1, 0))
    rc, err, out = t.assemble(source)
    want = expect_file(code, m=32, io=8, caps=(2, 9), data=data)
    if rc != 0 or out != want:
        raise SystemExit(f"FAIL layout: exit {rc} {err}\ngot  {out and out.hex()}\nwant {want.hex()}")
    # Memory defaults to exactly the data.
    rc, err, out = t.assemble(".data\n.byte 1,2,3\n")
    if rc != 0 or out != expect_file(b"", m=3, data=bytes([1, 2, 3])):
        raise SystemExit(f"FAIL default memory: exit {rc} {err}")


BAD_SOURCE = [
    ("frob r1", "unknown instruction"),
    (".frob", "unknown directive"),
    ("li r16, 1", "register"),
    ("li r-1, 1", "register"),
    ("li x1, 1", "register"),
    ("mov r1", "wrong number of operands"),
    ("mov r1, r2, r3", "wrong number of operands"),
    ("halt", "wrong number of operands"),
    ("sel r1, r2, r3", "wrong number of operands"),
    ("sel r1, r2, r3, r16", "register"),
    ("li r1, 2147483648", "signed 32-bit"),
    ("li r1, -2147483649", "signed 32-bit"),
    ("li r1, 4294967295", "signed 32-bit"),
    ("load8 r1, r2, 2147483648", "signed 32-bit"),
    ("jmp 4294967296", "unsigned 32-bit"),
    ("jmp -1", "unsigned 32-bit"),
    ("host 4294967296", "unsigned 32-bit"),
    ("li r1, 18446744073709551616", "number or a label"),
    ("li r1, 12x", "number or a label"),
    ("jmp nowhere", "unknown label"),
    ("a:\na:", "label defined twice"),
    (".a:", "cannot start with a dot"),
    (".data\nli r1, 1", "outside .code"),
    (".byte 1", "outside .data"),
    (".ascii \"x\"", "outside .data"),
    (".zero 1", "outside .data"),
    (".data\n.byte 256", "fit a byte"),
    (".data\n.byte -129", "fit a byte"),
    (".data\n.quad 18446744073709551616", "number or a label"),
    (".data\n.ascii unquoted", "quoted string"),
    (".data\n.ascii \"bad\\q\"", "unknown escape"),
    (".mem 1\n.data\n.byte 1,2", "does not fit"),
    (".mem x", "size"),
    ("hostio 1\nhalt r0", "needs a buffer"),
    ("x" * 5000, "too long"),
]


def check_refusals(t):
    for source, needle in BAD_SOURCE:
        rc, err, out = t.assemble(source + "\n")
        if rc == 0 or needle not in err or out is not None:
            raise SystemExit(f"FAIL refusal of {source[:60]!r}: exit {rc}, wrote {out is not None}, said {err[:200]!r}")


def check_examples(t):
    for name, stdout, status in [("hello", b"Hello from nanoFahr\n", 0),
                                 ("sieve", "".join(f"{p}\n" for p in PRIMES).encode(), len(PRIMES)),
                                 ("gcd", b"21\n", 21),
                                 ("factorial", b"3628800\n", 0)]:
        with open(os.path.join(ROOT, "examples", name + ".nfahr")) as f:
            rc, err, out = t.assemble(f.read())
        if rc != 0:
            raise SystemExit(f"FAIL example {name}: {err}")
        path = os.path.join(t.work, name + ".nfb")
        with open(path, "wb") as f:
            f.write(out)
        done = t.run_file(path, "--allow", "1")
        if done.returncode != status or done.stdout != stdout:
            raise SystemExit(f"FAIL example {name}: exit {done.returncode}, printed {done.stdout[:200]!r}, {done.stderr[:200]!r}")
        # Without the capability the file does not start at all.
        done = t.run_file(path)
        if done.returncode != 125 or done.stdout != b"" or b"not allowed" not in done.stderr:
            raise SystemExit(f"FAIL example {name} ran without its capability: exit {done.returncode}")
        # An extra allowance changes nothing: it holds only what it asked for.
        done = t.run_file(path, "--allow", "1", "--allow", "2")
        if done.returncode != status or done.stdout != stdout:
            raise SystemExit(f"FAIL example {name} with an extra allowance")
        done = t.run_file(path, "--allow", "1", "--max-mem", "1")
        if done.returncode != 125 or b"limits" not in done.stderr:
            raise SystemExit(f"FAIL example {name} ran over a memory limit: exit {done.returncode}")
        done = t.run_file(path, "--allow", "1", "--fuel", "3")
        if done.returncode != 126 or b"out of fuel" not in done.stderr:
            raise SystemExit(f"FAIL example {name} did not stop on fuel: exit {done.returncode}")


def check_echo(t):
    """echo copies stdin to stdout in chunks, exactly, and needs the read capability too."""
    with open(os.path.join(ROOT, "examples", "echo.nfahr")) as f:
        rc, err, out = t.assemble(f.read())
    if rc != 0:
        raise SystemExit(f"FAIL example echo: {err}")
    path = os.path.join(t.work, "echo.nfb")
    with open(path, "wb") as f:
        f.write(out)
    # Every byte, several times over, so the copy crosses the io buffer repeatedly.
    data = bytes(range(256)) * 3
    done = t.run_file(path, "--allow", "1", "--allow", "2", stdin=data)
    if done.returncode != 0 or done.stdout != data:
        raise SystemExit(f"FAIL example echo: exit {done.returncode}, {len(done.stdout)} bytes out")
    # Empty input: it halts at once and prints nothing.
    done = t.run_file(path, "--allow", "1", "--allow", "2", stdin=b"")
    if done.returncode != 0 or done.stdout != b"":
        raise SystemExit(f"FAIL example echo on empty input: exit {done.returncode}")
    # It asks for the read capability as well, so the write one alone will not start it.
    done = t.run_file(path, "--allow", "1", stdin=b"hi\n")
    if done.returncode != 125 or b"not allowed" not in done.stderr:
        raise SystemExit(f"FAIL example echo ran without the read capability: exit {done.returncode}")


def check_floats(t):
    """A file that uses a float instruction declares the module, and one that does not, does not."""
    for name, op in FLOAT3.items():
        rc, err, out = t.assemble(f"{name} r1, r2, r3\nhalt r1\n")
        if rc != 0 or out != expect_file(ins(op, 1, 2, 3) + ins(1, 1), modules=1):
            raise SystemExit(f"FAIL {name}: exit {rc}, {err[:200]!r}")
    for name, op in FLOAT2.items():
        rc, err, out = t.assemble(f"{name} r1, r2\nhalt r1\n")
        if rc != 0 or out != expect_file(ins(op, 1, 2) + ins(1, 1), modules=1):
            raise SystemExit(f"FAIL {name}: exit {rc}, {err[:200]!r}")
    rc, err, out = t.assemble("halt r1\n")
    if rc != 0 or out != expect_file(ins(1, 1), modules=0):
        raise SystemExit("FAIL a file with no float instruction declares a module")
    # The square root of 144, through the conversions, as an exit code.
    source = "li r1, 144\nitof r2, r1\nfsqrt r3, r2\nftoi r4, r3\nhalt r4\n"
    rc, err, out = t.assemble(source)
    path = os.path.join(t.work, "root.nfb")
    with open(path, "wb") as f:
        f.write(out)
    done = t.run_file(path)
    if done.returncode != 12:
        raise SystemExit(f"FAIL the square root of 144 exited {done.returncode}: {done.stderr[:200]!r}")
    # A file that claims no module gains nothing: the same code traps instead of running.
    with open(path, "wb") as f:
        f.write(out[:48] + bytes(8) + out[56:])
    done = t.run_file(path)
    if done.returncode == 12 or b"illegal" not in done.stderr.lower():
        raise SystemExit(f"FAIL a file hiding its float use exited {done.returncode}: {done.stderr[:200]!r}")


def check_hostile_files(t):
    """Damage to a real file is refused or runs safely, and the runner never crashes."""
    # This build has only f64, so a file that needs anything else is refused up front.
    halt = ins(2, 0, imm=0) + ins(1, 0)
    with tempfile.TemporaryDirectory() as tmp:
        for modules, status in [(0, 0), (1, 0), (2, 125), (4, 125), (3, 125)]:
            path = os.path.join(tmp, "m.nfb")
            with open(path, "wb") as f:
                f.write(expect_file(halt, modules=modules))
            done = t.run_file(path)
            if done.returncode != status or (status == 125 and b"module" not in done.stderr):
                raise SystemExit(f"FAIL a file needing modules {modules} exited {done.returncode}")
    with open(os.path.join(ROOT, "examples", "sieve.nfahr")) as f:
        _, _, good = t.assemble(f.read())
    path = os.path.join(t.work, "bad.nfb")
    rng = random.Random(7)
    refused = ran = 0
    # A sanitizer may report by exiting normally, so a clean exit status is not enough.
    env = dict(os.environ, ASAN_OPTIONS="abort_on_error=1", UBSAN_OPTIONS="abort_on_error=1")
    for i in range(300):
        bad = bytearray(good)
        for _ in range(rng.randrange(1, 4)):
            bad[rng.randrange(len(bad))] = rng.randrange(256)
        with open(path, "wb") as f:
            f.write(bad)
        done = subprocess.run([t.nfrun, "--allow", "1", "--fuel", "20000", path], capture_output=True, env=env)
        if done.returncode < 0 or b"Sanitizer" in done.stderr or b"runtime error" in done.stderr:
            raise SystemExit(f"FAIL the runner failed on a damaged file, index {i}, exit {done.returncode}: {bytes(bad).hex()}")
        if done.returncode == 125:
            refused += 1
        else:
            ran += 1
    if refused < 50 or ran < 50:
        raise SystemExit(f"FAIL coverage: {refused} damaged files refused and {ran} run, want 50 of each")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nfas", action="append", required=True)
    ap.add_argument("--nfrun", action="append", required=True)
    args = ap.parse_args()
    if len(args.nfas) != len(args.nfrun):
        print("FAIL give --nfas and --nfrun in pairs")
        return 1
    with tempfile.TemporaryDirectory(prefix="nf_asm") as work:
        for nfas, nfrun in zip(args.nfas, args.nfrun):
            t = Tools(nfas, nfrun, work)
            check_encoding(t, random.Random(11))
            check_layout(t)
            check_refusals(t)
            check_examples(t)
            check_echo(t)
            check_floats(t)
            check_hostile_files(t)
    print(f"PASS asm: encoding, layout, {len(BAD_SOURCE)} refusals, 4 examples, echo and damaged files, on {len(args.nfas)} builds")
    return 0


if __name__ == "__main__":
    sys.exit(main())
