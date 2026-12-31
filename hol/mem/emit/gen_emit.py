#!/usr/bin/env python3
"""Deterministic generator: nanoFahr asm (frc `asm` output) -> HOL4 `instr list` literal, and the 8-byte encoding.

Single source of truth for the P1 memory-model pin (hol/mem/memEmitScript.sml) and the golden-diff (golden_emit.py).
Parses the .code section, resolves symbolic labels to 0-based instruction indices (nanoFahr PC units, per
machineScript goto/step), and emits each instruction as an `instr` constructor term matching hol/machineScript.sml's
Datatype and byte encoding (byte0 opcode, 1 a, 2 b, 3 c, 4..7 little-endian 32-bit immediate).

The committed HOL `canonical_prog` literal is transcription only: it is this script's output, re-checked each CI run by
golden_emit.py. nfas is not trusted -- the bytes<->instr correspondence is a HOL theorem (memEmitScript fetch_canonical_prog).

  gen_emit.py FILE.asm            emit the HOL Definition block (as embedded in memEmitScript.sml)
  gen_emit.py --bytes FILE.asm    emit the raw assembled code bytes (stdout, binary)
"""
import re
import sys

ALU = {"add": "Add", "sub": "Sub", "mul": "Mul", "and": "And", "or": "Or", "xor": "Xor",
       "shl": "Shl", "shr": "Shr", "ltu": "Ltu", "eq": "Eq", "slt": "Slt", "sra": "Sra",
       "mulhu": "Mulhu", "cadd": "Cadd", "csub": "Csub", "cmul": "Cmul"}
ALU_OP = {"Add": 16, "Sub": 17, "Mul": 18, "And": 19, "Or": 20, "Xor": 21, "Shl": 22, "Shr": 23,
          "Ltu": 24, "Eq": 25, "Slt": 28, "Sra": 29, "Mulhu": 80, "Cadd": 81, "Csub": 82, "Cmul": 83}
LOADW = {"load8": "W8", "load16": "W16", "load32": "W32", "load64": "W64"}
STOREW = {"store8": "W8", "store16": "W16", "store32": "W32", "store64": "W64"}
LOAD_OP = {"W8": 32, "W16": 36, "W32": 37, "W64": 33}
STORE_OP = {"W8": 34, "W16": 38, "W32": 39, "W64": 35}


def reg(tok):
    m = re.fullmatch(r"r(\d+)", tok)
    if not m:
        raise ValueError("not a register: %r" % tok)
    n = int(m.group(1))
    assert 0 <= n < 16, "register out of range: %s" % tok
    return n


def w32(n):
    # Parenthesise negatives so HOL reads `(-24w)` as a word literal, not infix subtraction.
    return ("(-%dw)" % (-n)) if n < 0 else ("%dw" % n)


def parse(path):
    """(instrs, labels): instrs a list of (mnemonic, [operand tokens]); labels name -> instruction index. .code only."""
    instrs, labels, in_code = [], {}, False
    for raw in open(path):
        line = raw.split(";", 1)[0].strip()
        if not line:
            continue
        if line.startswith("."):
            in_code = (line.split()[0] == ".code")
            continue
        if not in_code:
            continue
        if line.endswith(":"):
            name = line[:-1].strip()
            assert name not in labels, "duplicate label %s" % name
            labels[name] = len(instrs)
            continue
        parts = line.replace(",", " ").split()
        instrs.append((parts[0], parts[1:]))
    return instrs, labels


def to_term(mnem, ops, labels):
    if mnem == "li":    return "Li %d %s" % (reg(ops[0]), w32(int(ops[1])))
    if mnem == "mov":   return "Mov %d %d" % (reg(ops[0]), reg(ops[1]))
    if mnem == "halt":  return "Halt %d" % reg(ops[0])
    if mnem in ALU:     return "Alu %s %d %d %d" % (ALU[mnem], reg(ops[0]), reg(ops[1]), reg(ops[2]))
    if mnem in LOADW:   return "Load %s %d %d %s" % (LOADW[mnem], reg(ops[0]), reg(ops[1]), w32(int(ops[2])))
    if mnem in STOREW:  return "Store %s %d %d %s" % (STOREW[mnem], reg(ops[0]), reg(ops[1]), w32(int(ops[2])))
    if mnem == "jmp":   return "Jmp %d" % labels[ops[0]]
    if mnem == "bnz":   return "Bnz %d %d" % (reg(ops[0]), labels[ops[1]])
    if mnem == "jal":   return "Jal %d %d" % (reg(ops[0]), labels[ops[1]])
    if mnem == "jr":    return "Jr %d" % reg(ops[0])
    raise ValueError("unhandled mnemonic: %s %r" % (mnem, ops))


def enc(mnem, ops, labels):
    """The 8 bytes of one instruction, mirroring machineScript asm1/enc_bytes: [op,a,b,c, imm LE]."""
    o = a = b = c = imm = 0
    if mnem == "li":        o, a, imm = 2, reg(ops[0]), int(ops[1])
    elif mnem == "mov":     o, a, b = 3, reg(ops[0]), reg(ops[1])
    elif mnem == "halt":    o, a = 1, reg(ops[0])
    elif mnem in ALU:       o, a, b, c = ALU_OP[ALU[mnem]], reg(ops[0]), reg(ops[1]), reg(ops[2])
    elif mnem in LOADW:     o, a, b, imm = LOAD_OP[LOADW[mnem]], reg(ops[0]), reg(ops[1]), int(ops[2])
    elif mnem in STOREW:    o, a, b, imm = STORE_OP[STOREW[mnem]], reg(ops[0]), reg(ops[1]), int(ops[2])
    elif mnem == "jmp":     o, imm = 48, labels[ops[0]]
    elif mnem == "bnz":     o, a, imm = 49, reg(ops[0]), labels[ops[1]]
    elif mnem == "jal":     o, a, imm = 50, reg(ops[0]), labels[ops[1]]
    elif mnem == "jr":      o, a = 51, reg(ops[0])
    else: raise ValueError("unhandled mnemonic: %s" % mnem)
    imm &= 0xFFFFFFFF
    return bytes([o, a, b, c, imm & 0xFF, (imm >> 8) & 0xFF, (imm >> 16) & 0xFF, (imm >> 24) & 0xFF])


def assemble(instrs, labels):
    return b"".join(enc(m, o, labels) for (m, o) in instrs)


def emit_hol(instrs, labels):
    terms = [to_term(m, o, labels) for (m, o) in instrs]
    entries = "; ".join("%s=%d" % (k, labels[k]) for k in
                        ["F2", "F3", "F4", "N45", "N46", "N47", "N48", "N51"] if k in labels)
    return (
        "(* GENERATED from frc asm by gen_emit.py -- do not edit by hand. *)\n"
        "(* %d instructions *)\n" % len(terms) +
        "Definition canonical_prog_def:\n  canonical_prog : instr list = [\n" +
        ";\n".join("    " + t for t in terms) +
        "\n  ]\nEnd\n\n" +
        "(* routine entry PCs: %s *)\n" % entries
    )


def main():
    argv = sys.argv[1:]
    as_bytes = argv[:1] == ["--bytes"]
    if as_bytes:
        argv = argv[1:]
    path = argv[0] if argv else "canonical.asm"
    instrs, labels = parse(path)
    if as_bytes:
        sys.stdout.buffer.write(assemble(instrs, labels))
    else:
        sys.stdout.write(emit_hol(instrs, labels))
    sys.stderr.write("instrs=%d labels=%d\n" % (len(instrs), len(labels)))


if __name__ == "__main__":
    main()
