#!/usr/bin/env python3
"""Translates a .nfb file to C, ahead of time, to find out how close to native the machine
can get while keeping its guarantees. An experiment with no proofs. It ends in exactly the
state nf_step reaches, fuel included, and the harness checks that.

Usage: nf2c.py FILE.nfb PROGRAM VARIANT OUT.c

VARIANT is a list joined by +:
  calls     only the program's entry and the return of each jal are entered through jr.
            Any other target leaves the translated code for one step of nf_step, so a jr
            to any instruction still behaves as the machine says.
  any       every instruction can be entered through jr
  nofuel    no fuel: prices it
  nobounds  no bounds checks: prices them
"""
import struct
import sys


def main():
    path, program, variant, out = sys.argv[1:5]
    opts = set(variant.split("+"))
    data = open(path, "rb").read()
    magic, version, code_len, mem_size, io_cap, cap_count, data_len, modules = struct.unpack_from("<IIQQQQQQ", data, 0)
    off = 56 + 4 * cap_count
    code = [struct.unpack_from("<BBBBI", data, off + 8 * i) for i in range(code_len)]
    fuel = "nofuel" not in opts
    bounds = "nobounds" not in opts
    if mem_size < 8:
        sys.exit("memory too small for this experiment")

    def sext(v):
        return v - (1 << 32) if v >= 1 << 31 else v

    ALU = {16: "+", 17: "-", 18: "*", 19: "&", 20: "|", 21: "^"}
    TRANSFER = {48, 49, 50, 51}

    def fast(pc):
        op, a, b, c, imm = code[pc]
        last = pc + 1 >= code_len
        ok_a, ok_b, ok_c = a < 16, b < 16, c < 16
        if op == 2:
            return not last and ok_a and b == 0 and c == 0
        if op == 3:
            return not last and ok_a and ok_b and c == 0 and imm == 0
        if 16 <= op <= 27:
            return not last and ok_a and ok_b and ok_c and imm == 0
        if 32 <= op <= 35:
            return not last and ok_a and ok_b and c == 0
        if op == 48:
            return a == 0 and b == 0 and c == 0 and imm < code_len
        if op in (49, 50):
            return not last and ok_a and b == 0 and c == 0 and imm < code_len
        if op == 51:
            return ok_a and b == 0 and c == 0 and imm == 0
        return False

    is_fast = [fast(pc) for pc in range(code_len)]

    # rem: instructions from here to the end of the block, as in nf_predecode
    rem = [0] * (code_len + 1)
    for pc in range(code_len - 1, -1, -1):
        if not is_fast[pc]:
            rem[pc] = 0
        elif code[pc][0] in TRANSFER:
            rem[pc] = 1
        else:
            rem[pc] = 1 + rem[pc + 1]

    entries = set(range(code_len)) if "any" in opts else {0}
    if "any" not in opts:
        for pc in range(code_len):
            if is_fast[pc] and code[pc][0] == 50:
                entries.add(pc + 1)

    # A label needs a charge when control arrives by a transfer, not by falling through.
    jump_targets = set()
    for pc in range(code_len):
        if is_fast[pc]:
            op, a, b, c, imm = code[pc]
            if op in (48, 49, 50):
                jump_targets.add(imm)
            if op == 49:
                jump_targets.add(pc + 1)

    w = []
    emit = w.append
    name = f"aot_{program}_{variant.replace('+', '_')}"
    emit('#include "bench.h"\n')
    emit(f"static void {name}_once(const nf_prog *p, nf_state *s)\n{{")
    for i in range(16):
        emit(f"    uint64_t r{i} = s->regs[{i}];")
    emit("    uint64_t fuel = s->fuel;\n    uint64_t pc = s->pc;\n    uint8_t *m = p->mem;")
    emit("    const uint64_t lim1 = p->mem_size - 1;\n    const uint64_t lim8 = p->mem_size - 8;\n    uint64_t ea;")
    emit("    goto dispatch;")

    def charge(pc):
        """Charging for the block at pc; too little fuel leaves for one step of nf_step."""
        if not fuel or rem[pc] == 0:
            return f"goto L{pc};"
        return f"if (fuel < {rem[pc]}ULL) {{ pc = {pc}ULL; goto leave; }} fuel = fuel - {rem[pc]}ULL; goto L{pc};"

    def enter(pc):
        return f"goto J{pc};"

    def trap(pc, status):
        refund = f"fuel = fuel + {rem[pc] - 1}ULL; " if fuel else ""
        return f"{{ {refund}pc = {pc}ULL; s->status = {status}; goto out; }}"

    for pc in range(code_len):
        op, a, b, c, imm = code[pc]
        if pc in jump_targets or pc in entries:
            # Falling through from above has already paid for this instruction.
            emit(f"    goto L{pc};\nJ{pc}: {charge(pc)}")
        emit(f"L{pc}:")
        if not is_fast[pc]:
            emit(f"    pc = {pc}ULL; goto leave;")
            continue
        if op == 2:
            emit(f"    r{a} = (uint64_t)({sext(imm)}LL);")
        elif op == 3:
            emit(f"    r{a} = r{b};")
        elif op in ALU:
            emit(f"    r{a} = r{b} {ALU[op]} r{c};")
        elif op == 22:
            emit(f"    r{a} = r{b} << (r{c} & 63);")
        elif op == 23:
            emit(f"    r{a} = r{b} >> (r{c} & 63);")
        elif op == 24:
            emit(f"    r{a} = r{b} < r{c};")
        elif op == 25:
            emit(f"    r{a} = r{b} == r{c};")
        elif op in (26, 27):
            sym = "/" if op == 26 else "%"
            emit(f"    if (r{c} == 0) {trap(pc, 'NF_TRAP_DIV_ZERO')}")
            emit(f"    r{a} = r{b} {sym} r{c};")
        elif 32 <= op <= 35:
            emit(f"    ea = r{b} + (uint64_t)({sext(imm)}LL);")
            lim = "lim1" if op in (32, 34) else "lim8"
            if bounds:
                emit(f"    if (ea > {lim}) {trap(pc, 'NF_TRAP_MEM_FAULT')}")
            if op == 32:
                emit(f"    r{a} = m[ea];")
            elif op == 33:
                emit(f"    r{a} = *(const uint64_t *)(m + ea);")
            elif op == 34:
                emit(f"    m[ea] = (uint8_t)r{a};")
            else:
                emit(f"    *(uint64_t *)(m + ea) = r{a};")
        elif op == 48:
            emit(f"    {enter(imm)}")
        elif op == 49:
            emit(f"    if (r{a} != 0) {{ {enter(imm)} }}")
            emit(f"    {enter(pc + 1)}")
        elif op == 50:
            emit(f"    r{a} = {pc + 1}ULL;")
            emit(f"    {enter(imm)}")
        elif op == 51:
            emit(f"    pc = r{a};")
            emit(f"    if (pc >= {code_len}ULL) {{ pc = {pc}ULL; s->status = NF_TRAP_BAD_PC; goto out; }}")
            emit("    goto dispatch;")

    emit("dispatch:\n    switch (pc) {")
    for pc in sorted(entries):
        emit(f"    case {pc}ULL: goto J{pc};")
    emit("    default: goto leave;\n    }")
    emit("leave:\n    /* The caller takes one step of nf_step and comes back. */")
    emit("out:")
    for i in range(16):
        emit(f"    s->regs[{i}] = r{i};")
    emit("    s->pc = pc;\n    s->fuel = fuel;\n}\n")

    emit(f"void {name}(const nf_prog *p, nf_state *s)\n{{")
    emit("    while (s->status == NF_RUNNING) {")
    emit(f"        {name}_once(p, s);")
    emit("        if (s->status == NF_RUNNING) {\n            nf_step(p, s);\n        }")
    emit("    }\n}")
    with open(out, "w") as f:
        f.write("\n".join(w) + "\n")


main()
