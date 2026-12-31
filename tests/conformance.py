#!/usr/bin/env python3
"""Checks a VM against the specification on generated programs. hol/vm/test/compare.py uses its vectors.

Every implementation must print the same final state as the reference, now the HOL4 machine
(hol/ref/nf_ref), checked against the retired Rocq machine's recorded answers. The run fails if the vectors did not do real work: every opcode
must finish without trapping, every ending must occur, and programs must run for a
meaningful number of instructions. Agreement on code never reached proves nothing.

usage: conformance.py --ref BIN --vm BIN [--vm BIN ...]
"""

import argparse
import random
import statistics
import struct
import subprocess
import sys

ALU = [*range(16, 26), 28, 29, 80, 81, 82, 83]
EXT = [4, 5, 6, 7]
DIV = [26, 27, 30, 31]
MEM = [32, 33, 34, 35, 36, 37, 38, 39]
FBIN = [96, 97, 98, 99]
FCMP = [100, 101, 102]
FUN1 = [104, 105, 106, 107, 108]
FLOATS = FBIN + FCMP + FUN1
WIDTH = {32: 1, 34: 1, 36: 2, 38: 2, 37: 4, 39: 4, 33: 8, 35: 8}
ALL_OPCODES = {1, 2, 3, *EXT, *ALU, *DIV, *MEM, *FLOATS, 48, 49, 50, 51, 64, 65}
ALL_ENDINGS = set(range(1, 10))
IO_CAP = 32  # NF_TEST_IO_CAP in tests/harness.h
LYING_CAP = 7  # NF_TEST_LYING_CAP in tests/harness.h
F64_MODULE = 1  # module_f64 in hol/machineScript.sml
# Each kind of float: zeros, ones, subnormals, the ends of the range, infinities, NaNs with
# different payloads and signs, the edges of 64-bit integers, and values that round.
FLOAT_EDGES = [0, 2**63, 0x3FF0000000000000, 0xBFF0000000000000, 0x3FE0000000000000, 0x3FF8000000000000,
               0xBFF8000000000000, 1, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x7FEFFFFFFFFFFFFF, 0xFFEFFFFFFFFFFFFF,
               0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000000, 0x7FF0000000000001,
               0xFFF4000000000123, 0x4330000000000000, 0x4340000000000001, 0x43DFFFFFFFFFFFFF, 0x43E0000000000000,
               0xC3E0000000000000, 0xC3E0000000000001, 0x43F0000000000000, 0x3FB999999999999A, 0x3FC999999999999A,
               0x36A0000000000000, 0x47EFFFFFFFFFFFFF, 0x47F0000000000000]
# The same for f32, in the low half, some with something in the top half that must be ignored.
SINGLE_EDGES = [0, 0x80000000, 0x3F800000, 0xBF800000, 1, 0x007FFFFF, 0x00800000, 0x7F7FFFFF, 0x7F800000, 0xFF800000,
                0x7FC00000, 0xFFC00000, 0x7F800001, 0xFFA00123, 0xDEADBEEF3F800000, 0xFFFFFFFF7FC00000]
INTERESTING = [0, 1, 2, 7, 8, 63, 64, 255, 256, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF]
ALL_CAPS = 2**64 - 1

# Floors for the checks on the vectors themselves. MIN_LOOP_MEDIAN is well below
# what the generator produces, and exists to fail if it stops producing long runs.
MIN_RANDOM = 1000
MIN_LOOP_MEDIAN = 200
MIN_HOST_CALLS = 200
MIN_BYTE_CALLS = 100



def ins(op, a=0, b=0, c=0, imm=0):
    return struct.pack("<BBBBI", op, a, b, c, imm & 0xFFFFFFFF)


def li(a, imm):
    return ins(2, a, imm=imm)


def set_bit(reg, bit, scratch=15):
    """reg := 1 << bit, reaching bits an immediate cannot."""
    return li(reg, 1) + li(scratch, bit) + ins(22, reg, reg, scratch)


def load_constant(reg, value, scratch=14, shift=15):
    """reg := value, for any 64-bit value, built from 16-bit pieces."""
    code = li(reg, 0) + li(shift, 16)
    for piece in [(value >> s) & 0xFFFF for s in (48, 32, 16, 0)]:
        code += ins(22, reg, reg, shift) + li(scratch, piece) + ins(20, reg, reg, scratch)
    return code


def hostio(in_addr, in_len, out_addr, out_limit, cap=0, arg=5, big=False):
    """Sets up and makes one byte call. big builds values an immediate cannot hold."""
    load = load_constant if big else li
    regs = load(1, in_addr) + load(2, in_len) + load(3, out_addr) + load(4, out_limit) + load(5, arg)
    return regs + ins(65, imm=cap)


def directed():
    """Each boundary the theorems talk about, stated exactly once."""
    halt = ins(1, 0)
    out = [
        (16, 10, 0, b""),                                     # no code at all
        (16, 0, 0, halt),                                     # no fuel
        (16, 1, 0, halt),                                     # exactly enough fuel
        (16, 10, 0, ins(0)),                                  # opcode 0 is illegal
        (16, 10, 0, b"\xff" * 8),                             # unknown opcode
        (16, 10, 0, ins(1, 16)),                              # register out of range
        (16, 10, 0, ins(1, 0, 1)),                            # unused field set
        (16, 10, 0, ins(2, 0)),                               # li runs off the end
        (16, 10, 0, ins(48, imm=7)),                          # jump out of the code
        (16, 10, 0, ins(48, imm=0)),                          # loop until out of fuel
        (16, 10, 0, li(1, 5) + ins(51, 1)),                   # jr out of the code
        (16, 10, 0, li(1, -1) + ins(51, 1)),                  # jr to the top address
        (16, 10, 0, ins(50, 3, imm=9)),                       # jal sets reg, then traps
        (16, 10, 0, ins(50, 3, imm=1) + ins(1, 3)),           # jal returns pc + 1
        (16, 10, 0, li(1, 2) + ins(51, 1) + halt),            # jr that lands somewhere
        (16, 10, 0, li(1, 7) + ins(27, 2, 1, 0) + halt),      # remu by zero
        (16, 10, 0, li(1, 7) + ins(26, 2, 1, 0) + halt),      # divu by zero
        (16, 10, 0, li(1, -1) + li(2, 3) + ins(26, 3, 1, 2) + ins(27, 4, 1, 2) + halt),
        (16, 10, 0, li(1, -1) + li(2, 1) + ins(16, 3, 1, 2) + ins(17, 4, 0, 2) + halt),
        (16, 10, 0, li(1, -1) + li(2, 65) + ins(22, 3, 1, 2) + ins(23, 4, 1, 2) + halt),
        (16, 20, 0, li(1, -1) + ins(24, 2, 0, 1) + ins(24, 3, 1, 0) + ins(25, 4, 1, 1) + halt),
    ]
    # Division, signed operations, multiply-high and extension, on values either side of each edge. Unsigned division by a divisor
    # above 2^63 is where a shift-and-subtract divider has to carry a bit.
    edges = [0, 1, 2, 3, 0x7F, 0x80, 0xFF, 0x100, 0x7FFF, 0x8000, 0xFFFF, 0x10000, 0x7FFFFFFF, 0x80000000,
             0xFFFFFFFF, 0x100000000, 0x123456789ABCDEF0, 2**62, 2**64 - 2**62, 3037000499, 3037000500,
             2**64 - 3037000500, 2**63 - 1, 2**63, 2**63 + 1, 2**64 - 2, 2**64 - 1]
    for x in edges:
        for op in EXT:
            out.append((16, 60, 0, load_constant(1, x) + ins(op, 2, 1) + ins(1, 2)))
        for y in edges:
            pair = load_constant(1, x) + load_constant(2, y, scratch=12, shift=13)
            for op in [26, 27, 28, 29, 30, 31, 80, 81, 82, 83]:
                out.append((16, 60, 0, pair + ins(op, 3, 1, 2) + ins(1, 3)))
    # Float arithmetic and comparison on every pair of edges, and the rest on each edge.
    for x in FLOAT_EDGES:
        for op in FUN1:
            out.append((16, 60, 0, load_constant(1, x) + ins(op, 2, 1) + ins(1, 2)))
        for y in FLOAT_EDGES:
            pair = load_constant(1, x) + load_constant(2, y, scratch=12, shift=13)
            for op in FBIN + FCMP:
                out.append((16, 60, 0, pair + ins(op, 3, 1, 2) + ins(1, 3)))
    for x in edges + SINGLE_EDGES:
        for op in FUN1:
            out.append((16, 60, 0, load_constant(1, x) + ins(op, 2, 1) + ins(1, 2)))
    # ftoi at every exponent, with bits at both ends of the fraction.
    for e in range(1015, 1095):
        for fr in [0, 1, 2**51, 2**52 - 1]:
            for sign in [0, 2**63]:
                out.append((16, 60, 0, load_constant(1, sign + (e << 52) + fr) + ins(106, 2, 1) + ins(1, 2)))
    # Without the module a float opcode is illegal, whatever the operands, and with it the same
    # bytes run. Other modules do not turn it on, and no module changes an integer instruction.
    for op in FLOATS:
        code = li(1, 1) + ins(op, 2, 1, 1 if op not in FUN1 else 0) + ins(1, 2)
        for modules in [0, 2, 0xFFFFFFFFFFFFFFFE, 1, 3, 2**64 - 1]:
            out.append((16, 10, 0, code, modules))
    for modules in [0, 2, 2**64 - 1]:
        out.append((16, 10, 0, li(1, 7) + ins(16, 2, 1, 1) + ins(1, 2), modules))
    # Every opcode with every field set to a value that may not be legal there,
    # so that accepting a non-canonical encoding cannot go unnoticed.
    for op in sorted(ALL_OPCODES):
        for value in [1, 15, 16, 255]:
            out += [
                (16, 5, ALL_CAPS, ins(op, a=value) + halt),
                (16, 5, ALL_CAPS, ins(op, b=value) + halt),
                (16, 5, ALL_CAPS, ins(op, c=value) + halt),
                (16, 5, ALL_CAPS, ins(op, imm=value) + halt),
            ]
    # Memory bounds on both sides of the last valid address, for every width.
    for size in [0, 1, 2, 3, 4, 5, 7, 8, 9, 16]:
        for base in [-9, -8, -4, -2, -1, 0, 1, size - 8, size - 7, size - 4, size - 3, size - 2, size - 1, size, size + 1]:
            for op in MEM:
                out.append((size, 20, 0, li(1, -2) + li(2, base) + ins(op, 1, 2) + halt))
    # An address that only lands in bounds because the addition wraps.
    out.append((16, 20, 0, li(2, -1) + ins(34, 2, 2, imm=1) + ins(33, 3, 2, imm=1) + halt))
    out.append((16, 20, 0, li(2, 0x7FFFFFFF) + li(3, 2) + ins(18, 2, 2, 3)
                + ins(34, 2, 2, imm=0xFFFFFFFF) + halt))
    # Writing on the last instruction takes effect, then the pc traps.
    out.append((16, 10, 0, li(1, 77) + ins(34, 1, 0)))
    # Capabilities: held, not held, past the end of the table, and the world.
    host = li(1, 11) + li(2, 13)
    out += [
        (16, 20, 0b1, host + ins(64, imm=0) + ins(64, imm=0) + halt),
        (16, 20, 0b0, host + ins(64, imm=0) + halt),
        (16, 20, 1 << 63, host + ins(64, imm=63) + halt),
        (16, 20, 1 << 63, host + ins(64, imm=64) + halt),
        (16, 20, ALL_CAPS, host + ins(64, imm=0xFFFFFFFF) + halt),
        (16, 20, 0b1, ins(64, imm=0)),
    ]
    # High address bits: each is out of bounds unless something truncates it.
    for bit in [8, 16, 31, 32, 40, 48, 56, 63]:
        for op in MEM:
            out.append((16, 20, 0, set_bit(2, bit) + ins(op, 1, 2) + halt))
            out.append((16, 20, 0, set_bit(2, bit) + li(3, 3) + ins(16, 2, 2, 3) + ins(op, 1, 2) + halt))
        out.append((16, 20, 0, set_bit(2, bit) + ins(51, 2) + halt))  # jr
    # All 64 bits of a value survive a store and a load.
    for bit in [7, 8, 31, 32, 55, 56, 63]:
        out.append((16, 20, 0, set_bit(1, bit) + li(2, 0) + ins(35, 1, 2) + ins(33, 3, 2) + ins(1, 3)))
    out.append((16, 20, 0, li(1, -1) + li(2, 0) + ins(35, 1, 2) + ins(33, 3, 2) + ins(1, 3)))
    # Each width writes and reads exactly its own bytes, little endian.
    word = load_constant(1, 0x8877665544332211)
    for store, load in [(34, 32), (38, 36), (39, 37), (35, 33)]:
        for at in [0, 1, 8]:
            read = b"".join(ins(32, 3, 2, imm=k) + ins(22, 4, 4, 5) + ins(20, 4, 4, 3) for k in range(16))
            out.append((24, 200, 0, word + li(2, at) + ins(store, 1, 2) + ins(load, 6, 2)
                        + li(4, 0) + li(5, 8) + li(2, 0) + read + ins(1, 6)))
    # Halt codes above 32 bits.
    out.append((16, 20, 0, set_bit(4, 63) + ins(1, 4)))
    # Large memory: both sides of the end of a block past 16-bit sizes.
    for size in [65535, 65536, 65540, 70000]:
        for base in [size - 9, size - 8, size - 4, size - 3, size - 2, size - 1, size]:
            for op in MEM:
                out.append((size, 20, 0, li(1, -2) + li(2, base) + ins(op, 1, 2) + halt))
    # Sizes above 32 bits, which the runner gives sparse memory. A truncated size or
    # address disagrees here. These touch only the mapped low 2^36 bytes, or fault.
    bit32, bit35 = 2**32, 2**35
    for size, base in [(bit32, 0), (bit32, bit32 - 1), (bit32, bit32), (bit32 + 16, 0),
                       (bit32 + 16, bit32 + 8), (bit32 + 16, bit32 + 9), (bit32 + 16, bit32 + 16),
                       (bit35 + 8, bit35), (bit35 + 8, bit35 + 1), (2**36, 2**36 - 8), (2**36, 2**36 - 7),
                       (2**40, 16), (2**40, 2**40), (2**40, 2**40 + 1), (2**63, 16), (2**63, 2**63),
                       (2**64 - 1, 16), (2**64 - 1, 2**64 - 1), (2**64 - 8, 2**64 - 7),
                       (2**64 - 8, 2**64 - 1)]:
        for op in MEM:
            # Skip accesses the runner cannot back: in bounds, but past the mapping.
            width = WIDTH[op]
            if base + width <= size and base + width > 2**36:
                continue
            out.append((size, 40, 0, load_constant(2, base) + li(1, -2) + ins(op, 1, 2) + ins(1, 1)))
    # Byte calls. Fill memory first, so what crosses the boundary can be seen.
    fill = b"".join(li(7, 0x10 + k) + li(8, k) + ins(34, 7, 8) for k in range(16))
    after = ins(1, 0)
    for args in [
        (0, 4, 8, 4), (0, 4, 8, 2), (0, 2, 8, 4), (0, 0, 8, 4), (0, 4, 8, 0), (0, 0, 0, 0),
        (0, 8, 0, 8), (0, 8, 4, 8),                         # overlapping ranges
        (12, 4, 0, 4), (0, 4, 12, 4),                       # right at the end
        (12, 5, 0, 4), (0, 4, 12, 5),                       # one past the end
        (16, 0, 16, 0), (17, 0, 0, 0), (0, 0, 17, 0),       # empty, at and past the end
        (-1, 1, 0, 1), (0, 1, -1, 1), (-1, -1, 0, 1),       # top of the address space
    ]:
        out.append((16, 300, 1, fill + hostio(*args) + after))
    # Capability checks come first, whatever the ranges say.
    out.append((16, 300, 0, fill + hostio(0, 4, 8, 4) + after))
    out.append((16, 300, 0, fill + hostio(-1, 4, 8, 4) + after))
    out.append((16, 300, ALL_CAPS, fill + hostio(0, 4, 8, 4, cap=64) + after))
    # The buffer's limit, on memory large enough to be inside bounds.
    for in_len, limit in [(IO_CAP, IO_CAP), (IO_CAP + 1, 0), (0, IO_CAP + 1), (IO_CAP, IO_CAP + 1), (4096, 4096)]:
        out.append((8192, 40, 1, hostio(0, in_len, 4096, limit) + after))
    # A host that claims too much: nothing is written, and the world still moved.
    out.append((16, 300, 1 << LYING_CAP, fill + hostio(0, 4, 8, 4, cap=LYING_CAP) + after))
    out.append((16, 300, 1 << LYING_CAP, fill + hostio(0, 0, 8, 0, cap=LYING_CAP) + after))
    # Lengths that would wrap if added carelessly, and 64-bit arguments.
    out.append((16, 80, 1, hostio(8, 2**64 - 4, 0, 1, big=True) + after))
    out.append((16, 80, 1, hostio(0, 1, 8, 2**64 - 4, big=True) + after))
    out.append((16, 80, 1, hostio(0, 1, 8, 1, arg=2**63 + 9, big=True) + after))
    # Long code: pc and jump targets past 8 and 16 bits.
    out.append((16, 400, 0, li(1, 1) * 300 + halt))
    long_code = bytearray(8 * 70001)
    long_code[0:8] = ins(48, imm=70000)
    long_code[8 * 70000:8 * 70001] = halt
    out.append((16, 10, 0, bytes(long_code)))
    long_jump_out = bytearray(long_code)
    long_jump_out[0:8] = ins(48, imm=70001)
    out.append((16, 10, 0, bytes(long_jump_out)))
    return out


def random_instr(rng, length, mem_size):
    reg = lambda: rng.randrange(16)
    roll = rng.random()
    target = rng.randrange(length + 1)
    if roll < 0.04:
        return ins(rng.choice(FBIN + FCMP), reg(), reg(), reg())
    if roll < 0.08:
        return ins(rng.choice(FUN1), reg(), reg())
    if roll < 0.28:
        return li(reg(), rng.choice([rng.randrange(mem_size + 16), *INTERESTING, -rng.randrange(16)]))
    if roll < 0.55:
        return ins(rng.choice(ALU + DIV), reg(), reg(), reg())
    if roll < 0.75:
        return ins(rng.choice(MEM), reg(), reg(), imm=rng.choice([0, 1, 2, 4, 8, -1, -8, rng.randrange(mem_size + 8)]))
    if roll < 0.85:
        op = rng.choice([48, 49, 50])
        return ins(op, 0 if op == 48 else reg(), imm=target)
    if roll < 0.89:
        return ins(51, reg())
    if roll < 0.92:
        return ins(64, imm=rng.choice([0, 1, 2, 63, 64, 0xFFFFFFFF]))
    if roll < 0.95:
        return ins(65, imm=rng.choice([0, 1, 7, 63, 64, 0xFFFFFFFF]))
    if roll < 0.97:
        return ins(rng.choice([3, *EXT]), reg(), reg())
    if roll < 0.99:
        return bytes(rng.randrange(256) for _ in range(8))  # usually illegal
    return ins(1, reg())


def random_vector(rng):
    """Mostly dies young, and is what reaches strange states."""
    length = rng.randrange(1, 40)
    mem_size = rng.choice([0, 1, 8, 16, 64, 256])
    code = b"".join(random_instr(rng, length, mem_size) for _ in range(length))
    return (mem_size, rng.choice([1, 20, 100, 400]), rng.getrandbits(64), code, rng.choice([0, 1, 1, 1, 2, 3]))


def loop_vector(rng):
    """Stays alive: a counted loop over in-bounds memory, with host calls. r13 holds
    the addressable size, r14 the counter, r15 the constant 1, none written by the body."""
    mem_size = rng.choice([16, 64, 256, 1024])
    code = []
    for r in range(13):
        code.append(li(r, rng.choice([rng.randrange(1, 1000), -rng.randrange(1, 1000), *INTERESTING])))
    code.append(li(13, mem_size - 7))
    code.append(li(14, rng.randrange(5, 40)))
    code.append(li(15, 1))
    start = len(code)
    for _ in range(rng.randrange(8, 30)):
        pc = len(code)
        roll = rng.random()
        if roll < 0.10:
            code.append(ins(rng.choice(FBIN + FCMP), rng.randrange(13), rng.randrange(16), rng.randrange(16)))
        elif roll < 0.15:
            code.append(ins(rng.choice(FUN1), rng.randrange(13), rng.randrange(16)))
        elif roll < 0.35:
            code.append(ins(rng.choice(ALU), rng.randrange(13), rng.randrange(16), rng.randrange(16)))
        elif roll < 0.65:
            code.append(ins(27, 12, rng.randrange(16), 13))  # r12 := in-bounds address
            op = rng.choice(MEM)
            code.append(ins(op, rng.randrange(12), 12))
        elif roll < 0.70:
            code.append(ins(64, imm=rng.randrange(4)))
        elif roll < 0.75:
            # a byte call that usually succeeds: r12 is a valid address below size - 7
            code.append(ins(27, 12, rng.randrange(16), 13))
            code.append(ins(3, 1, 12))
            code.append(li(2, rng.randrange(8)))
            code.append(ins(27, 12, rng.randrange(16), 13))
            code.append(ins(3, 3, 12))
            code.append(li(4, rng.randrange(8)))
            code.append(ins(65, imm=rng.randrange(2)))
        elif roll < 0.82:
            code.append(ins(rng.choice(DIV), rng.randrange(13), rng.randrange(16), 15))
        elif roll < 0.90:
            code.append(ins(49, rng.randrange(16), imm=pc + 2))  # bnz over one
            code.append(li(rng.randrange(13), rng.randrange(100)))
        elif roll < 0.95:
            code.append(ins(50, 11, imm=pc + 2))  # jal over one
            code.append(ins(rng.choice([3, *EXT]), rng.randrange(13), rng.randrange(16)))
        else:
            code.append(li(11, pc + 2))  # jr to the instruction after next
            code.append(ins(51, 11))
    code.append(ins(17, 14, 14, 15))
    code.append(ins(49, 14, imm=start))
    code.append(ins(1, 0))
    return (mem_size, rng.choice([3000, 3000, 500]), 0b1011, b"".join(code))


def generate(count, loops, seed):
    rng = random.Random(seed)
    return (list(directed()),
            [random_vector(rng) for _ in range(count)],
            [loop_vector(rng) for _ in range(loops)])


SEL = 40
SEL_SEED = 20261209


def sel(a, b, c, d):
    """a := c if b is not 0, else d. The else register rides in the immediate."""
    return ins(SEL, a, b, c, imm=d)


def sel_directed():
    """The condition on whole words, every aliasing of the four registers, and each field out of range."""
    out = []
    conds = [0, 1, 2, 0x80, 0xFFFFFFFF, 0x100000000, 0xFFFFFFFF00000000, 2**63, 2**64 - 1]
    for x in conds:
        setup = load_constant(1, x) + load_constant(2, 0x1111222233334444, scratch=12, shift=13) + li(3, -7)
        for regs in [(4, 1, 2, 3), (1, 1, 2, 3), (2, 1, 2, 3), (3, 1, 2, 3), (4, 1, 1, 3), (4, 1, 2, 1), (4, 1, 2, 2),
                     (1, 1, 1, 1), (0, 1, 3, 2), (15, 1, 2, 3)]:
            a = regs[0]
            out.append((16, 80, 0, setup + sel(*regs) + ins(1, a)))
    # Fields: dest, condition and then-register must be registers; the immediate must name one, so 16 and every upper byte are illegal.
    setup = li(1, 5) + li(2, 6) + li(3, 7)
    for imm in [0, 3, 15, 16, 17, 255, 0x100, 0x103, 0x10000, 0x1000000, 0x80000000, 0xFFFFFFFF]:
        out.append((16, 20, 0, setup + ins(SEL, 4, 1, 2, imm=imm) + ins(1, 4)))
    for a, b, c in [(16, 1, 2), (1, 16, 2), (1, 2, 16), (255, 1, 2), (1, 255, 2), (1, 2, 255)]:
        out.append((16, 20, 0, setup + sel(a, b, c, 3) + ins(1, 1)))
    # The last instruction: sel writes, then the pc runs off the code.
    out.append((16, 20, 0, setup + sel(4, 1, 2, 3)))
    # Without the f64 module, and with every module: sel is core.
    for modules in [0, 2**64 - 1]:
        out.append((16, 20, 0, setup + sel(4, 1, 2, 3) + ins(1, 4), modules))
    return out


def sel_random(rng):
    length = rng.randrange(1, 40)
    mem_size = rng.choice([0, 8, 64])
    reg = lambda: rng.randrange(16)
    code = b"".join(sel(reg(), reg(), reg(), reg()) if rng.random() < 0.3 else random_instr(rng, length, mem_size)
                    for _ in range(length))
    return (mem_size, rng.choice([20, 100, 400]), rng.getrandbits(64), code, rng.choice([0, 1]))


def sel_loop(rng):
    """A counted loop whose body mixes sel with arithmetic: r14 the counter, r15 the constant 1, neither written by the body."""
    code = [li(r, rng.choice([0, 0, 1, -1, rng.randrange(1, 1000), *INTERESTING])) for r in range(14)]
    code.append(li(14, rng.randrange(5, 40)))
    code.append(li(15, 1))
    start = len(code)
    for _ in range(rng.randrange(8, 30)):
        if rng.random() < 0.5:
            code.append(sel(rng.randrange(14), rng.randrange(16), rng.randrange(16), rng.randrange(16)))
        else:
            code.append(ins(rng.choice(ALU), rng.randrange(14), rng.randrange(16), rng.randrange(16)))
    code.append(ins(17, 14, 14, 15))
    code.append(ins(49, 14, imm=start))
    code.append(ins(1, rng.randrange(14)))
    return (16, 3000, 0, b"".join(code))


def sel_vectors(count=1000, loops=100, seed=SEL_SEED):
    """The vectors for sel, apart from generate's: those have recorded answers from the retired oracle, which never knew sel."""
    rng = random.Random(seed)
    return sel_directed() + [sel_random(rng) for _ in range(count)] + [sel_loop(rng) for _ in range(loops)]


def oracle_knows_sel(ref_bin):
    """Whether the reference at ref_bin executes sel (opcode 40) rather than rejecting it as an unknown opcode. A reference built
    before sel existed traps on opcode 40, which turns the sel batch into a wall of spurious differences; callers abort with a clear
    message instead of reporting the implementation as wrong. Self-calibrating, so it needs no hard-coded status codes: a bare halt
    fixes the reference's normal-halt status, and a program whose only real work is one sel must end the same way."""
    halt = run_bin(ref_bin, to_line((16, 10, 0, ins(1, 0))) + "\n").stdout.split()
    probe = li(1, 1) + li(2, 5) + li(3, 6) + sel(4, 1, 2, 3) + ins(1, 4)
    got = run_bin(ref_bin, to_line((16, 20, 0, probe)) + "\n").stdout.split()
    return bool(halt) and bool(got) and got[0] == halt[0]


def modules_of(vec):
    """A vector has the f64 module unless it says otherwise."""
    return vec[4] if len(vec) > 4 else F64_MODULE


def to_line(vec):
    mem_size, fuel, mask, code = vec[:4]
    return f"{mem_size} {fuel} {mask} {modules_of(vec)} {code.hex() or '-'}"


def run_bin(binary, text, extra=()):
    return subprocess.run([binary, *extra], input=text, capture_output=True, text=True)


def compare(name, got, want, lines):
    got_lines, want_lines = got.splitlines(), want.splitlines()
    if got_lines == want_lines:
        print(f"PASS {name}: {len(want_lines)} vectors match the specification")
        return True
    print(f"FAIL {name}: {len(got_lines)} lines, expected {len(want_lines)}")
    for i, (g, w) in enumerate(zip(got_lines, want_lines)):
        if g != w:
            print(f"  first difference at vector {i}: {lines[i][:200]}\n    got  {g}\n    want {w}")
            break
    return False


def check_vectors(stderr, ref_lines, vectors, n_directed, n_random):
    """The tests themselves are under test here."""
    ok = True

    def fail(message):
        nonlocal ok
        print(f"FAIL coverage: {message}")
        ok = False

    if n_random < MIN_RANDOM:
        fail(f"only {n_random} random vectors, need {MIN_RANDOM}")

    completed = {}
    for l in stderr.splitlines():
        if l.startswith("op "):
            _, op, _, done = l.split()
            completed[int(op)] = int(done)
    never = sorted(op for op in ALL_OPCODES if completed.get(op, 0) == 0)
    if never:
        fail(f"opcodes that never finished without trapping: {never}")

    endings = {}
    used = []
    for vec, l in zip(vectors, ref_lines):
        fields = l.split()
        code = int(fields[0])
        endings[code] = endings.get(code, 0) + 1
        used.append(vec[1] - int(fields[3]))
    missing = sorted(ALL_ENDINGS - set(endings))
    if missing:
        fail(f"endings never seen: {missing}")

    loop_used = used[n_directed + n_random:]
    median = statistics.median(loop_used) if loop_used else 0
    if median < MIN_LOOP_MEDIAN:
        fail(f"loop programs ran a median of {median} instructions, need {MIN_LOOP_MEDIAN}")
    host_calls = completed.get(64, 0)
    if host_calls < MIN_HOST_CALLS:
        fail(f"only {host_calls} successful host calls, need {MIN_HOST_CALLS}")

    byte_calls = completed.get(65, 0)
    if byte_calls < MIN_BYTE_CALLS:
        fail(f"only {byte_calls} successful byte calls, need {MIN_BYTE_CALLS}")

    print(f"endings {dict(sorted(endings.items()))}")
    print(f"instructions run: {sum(used)} total, loop programs median {median:.0f}, "
          f"{host_calls} successful host calls, {byte_calls} byte calls")
    if ok:
        print(f"PASS coverage: all {len(ALL_OPCODES)} opcodes finished, all {len(ALL_ENDINGS)} endings reached")
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", required=True)
    ap.add_argument("--vm", action="append", required=True)
    ap.add_argument("--count", type=int, default=3000)
    ap.add_argument("--loops", type=int, default=300)
    ap.add_argument("--seed", type=int, default=20261102)
    args = ap.parse_args()

    dirs, rand, loops = generate(args.count, args.loops, args.seed)
    vectors = dirs + rand + loops
    lines = [to_line(v) for v in vectors]
    text = "\n".join(lines) + "\n"

    ref = run_bin(args.ref, text)
    if ref.returncode != 0:
        print(f"FAIL reference runner exited {ref.returncode}\n{ref.stderr[:2000]}")
        return 1

    ok = True
    coverage = None
    for binary in args.vm:
        got = run_bin(binary, text, ["-c"])
        if got.returncode != 0:
            print(f"FAIL {binary} exited {got.returncode}\n{got.stderr[:2000]}")
            ok = False
            continue
        ok = compare(binary, got.stdout, ref.stdout, lines) and ok
        if coverage is None:
            coverage = got.stderr

    if coverage is None:
        print("FAIL coverage: no VM ran to completion")
        return 1
    ok = check_vectors(coverage, ref.stdout.splitlines(), vectors, len(dirs), len(rand)) and ok

    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
