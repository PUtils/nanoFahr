#!/usr/bin/env python3
"""Plants one bug at a time in a scratch copy and requires it to be caught.

A check that has never failed has not been shown to check anything. Bugs in the C
must fail `make test`. Bugs in the specification must stop the proofs compiling, in
the file named beside each one, so a proof that fails for an unrelated reason does
not count. Faults in the checks themselves must make those checks fail.

A proof that stops compiling shows the proof was using that rule. It is good
evidence, not a theorem, and only covers the bugs listed here.

usage: mutation.py [scratch-dir]
"""

import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile

VM = "src/nf_vm.c"
CHECK = "src/nf_check.c"
MACHINE = "theories/Machine.v"
STEP = "theories/Step.v"
FILE = "src/nf_file.c"
FILE_SPEC = "theories/File.v"
NFAS = "tools/nfas.c"
NFRUN = "tools/nfrun.c"
THEORIES = ["Machine", "Step", "Theorems", "Encoding", "Isolation", "Invariants", "Examples", "File", "FloatSpec"]

C_MUTANTS = [
    (VM, "bounds check ignores the access width",
     "if (ea > p->mem_size - n) {", "if (ea > p->mem_size) {"),
    (VM, "bounds subtraction can underflow",
     "if (p->mem_size < n) {\n        return 0;\n    }\n", ""),
    (VM, "bounds check allows one byte past the end",
     "if (ea > p->mem_size - n) {", "if (ea > p->mem_size - n + 1) {"),
    (VM, "store writes one byte too many",
     "while (i < n) {\n        p->mem[ea + i] = (uint8_t)", "while (i <= n) {\n        p->mem[ea + i] = (uint8_t)"),
    (VM, "memory size truncated to 16 bits",
     "if (ea > p->mem_size - n) {", "if (ea > (p->mem_size & 0xFFFF) - n) {"),
    (VM, "memory size truncated to 32 bits",
     "if (ea > p->mem_size - n) {", "if (ea > (p->mem_size & 0xFFFFFFFFULL) - n) {"),
    (VM, "bounds check overflows at the top of the address space",
     "if (ea > p->mem_size - n) {", "if (ea + n > p->mem_size) {"),
    (VM, "address truncated to 32 bits",
     "uint64_t ea = base + nf_sext32(imm);\n    uint64_t v;", "uint64_t ea = (base + nf_sext32(imm)) & 0xFFFFFFFFULL;\n    uint64_t v;"),
    (VM, "capability table not consulted",
     "    if (held == 0) {\n        s->status = NF_TRAP_BAD_CAP;\n        return;\n    }\n    host = p->host;",
     "    host = p->host;"),
    (VM, "capability read past the table",
     "    uint64_t r;\n    if ((uint64_t)imm >= glen) {", "    uint64_t r;\n    if (0) {"),
    (VM, "checks one capability, calls another",
     "r = host(ctx, imm, a0, a1);", "r = host(ctx, 0, a0, a1);"),
    (VM, "jump target not checked",
     "if (target < p->code_len) {", "if (target < p->code_len || target >= p->code_len) {"),
    (VM, "jump target off by one",
     "if (target < p->code_len) {", "if (target <= p->code_len) {"),
    (VM, "jr target truncated to 32 bits",
     "nf_goto(p, s, target);", "nf_goto(p, s, target & 0xFFFFFFFFULL);"),
    (VM, "jmp target truncated to 16 bits",
     "case 48: /* jmp */\n        nf_goto(p, s, (uint64_t)imm);",
     "case 48: /* jmp */\n        nf_goto(p, s, (uint64_t)imm & 0xFFFF);"),
    (VM, "pc truncated to 8 bits",
     "s->pc = target;", "s->pc = target & 0xFF;"),
    (VM, "fuel not charged",
     "s->fuel = fuel - price;\n", ""),
    (VM, "illegal instruction not charged",
     "ok = nf_canonical(op, a, b, c, imm);\n    if (!ok) {\n        s->fuel = fuel - 1;\n", "ok = nf_canonical(op, a, b, c, imm);\n    if (!ok) {\n"),
    (VM, "bad pc not charged",
     "s->fuel = fuel - 1;\n        s->status = NF_TRAP_BAD_PC;", "s->status = NF_TRAP_BAD_PC;"),
    (VM, "the last unit of fuel is refused",
     "if (fuel < price) {", "if (fuel <= price) {"),
    (VM, "an instruction costs 2",
     "    (void)op;\n    return 1;", "    (void)op;\n    return 2;"),
    (VM, "shift amount not masked",
     "return x << (y & 63);", "return x << y;"),
    (VM, "immediate not sign extended",
     "if (imm >= 0x80000000u) {", "if (0) {"),
    (VM, "loads are big endian",
     "        b = p->mem[ea + i];\n", "        b = p->mem[ea + (n - 1 - i)];\n"),
    (VM, "load loses bit 63",
     "    return v;\n}\n\nstatic void nf_store", "    return v & 0x7FFFFFFFFFFFFFFFULL;\n}\n\nstatic void nf_store"),
    (VM, "divide by zero not trapped",
     "if (y == 0) {", "if (0) {"),
    (VM, "non-canonical load accepted",
     "if (!nf_is_reg(b)) { return 0; }\n    return nf_is_zero(c);",
     "if (!nf_is_reg(b)) { return 0; }\n    return 1;"),
    (VM, "register index not checked",
     "return r < NF_NUM_REGS;", "return r < 255;"),
    (VM, "host arguments swapped",
     "r = host(ctx, imm, a0, a1);", "r = host(ctx, imm, a1, a0);"),
    (VM, "signed comparison",
     "if (x < y) { return 1; }", "if ((int64_t)x < (int64_t)y) { return 1; }"),
    (VM, "jal saves the wrong return address",
     "s->regs[a] = next;", "s->regs[a] = next - 1;"),
    (VM, "store on the last instruction dropped",
     "nf_store(p, ea, width, v);",
     "if (next < p->code_len) { nf_store(p, ea, width, v); }"),
    (VM, "system steps the wrong instance",
     "nf_step(&insts[i].prog, &insts[i].state);", "nf_step(&insts[0].prog, &insts[0].state);"),
    (VM, "system runs a missing instance",
     "if (i >= count) {", "if (i > count) {"),
    (VM, "hostio skips the capability check",
     "    held = table[imm];\n    if (held == 0) {\n        s->status = NF_TRAP_BAD_CAP;\n        return;\n    }\n    ok = nf_in_bounds(p, in_addr",
     "    held = table[imm];\n    ok = nf_in_bounds(p, in_addr"),
    (VM, "hostio skips the input bounds check",
     "ok = nf_in_bounds(p, in_addr, in_len);", "ok = 1;"),
    (VM, "hostio skips the output bounds check",
     "ok = nf_in_bounds(p, out_addr, out_limit);", "ok = 1;"),
    (VM, "hostio allows input larger than the buffer",
     "if (in_len > io_cap) {", "if (0) {"),
    (VM, "hostio allows output larger than the buffer",
     "if (out_limit > io_cap) {", "if (0) {"),
    (VM, "hostio trusts the length the host claims",
     "if (n > out_limit) {", "if (0) {"),
    (VM, "hostio copies one byte too few in",
     "uint8_t b = p->mem[ea + i];\n        p->io_buf[i] = b;\n        i = i + 1;",
     "uint8_t b = p->mem[ea + i];\n        if (i + 1 < n) { p->io_buf[i] = b; }\n        i = i + 1;"),
    (VM, "hostio copies one byte too many out",
     "uint8_t b = p->io_buf[i];\n        p->mem[ea + i] = b;\n        i = i + 1;\n    }\n}",
     "uint8_t b = p->io_buf[i];\n        p->mem[ea + i] = b;\n        i = i + 1;\n    }\n    if (ea + i < p->mem_size) { p->mem[ea + i] = 0; }\n}"),
    (VM, "hostio forgets the returned length",
     "s->regs[1] = n;\n", ""),
    (VM, "hostio passes the wrong capability",
     "r = host(ctx, imm, arg, buf, in_len, out_limit, &out_len);",
     "r = host(ctx, 0, arg, buf, in_len, out_limit, &out_len);"),
    (VM, "slt compares unsigned",
     "if ((int64_t)x < (int64_t)y) { return 1; }", "if (x < y) { return 1; }"),
    (VM, "sra is a logical shift",
     "return (uint64_t)((int64_t)x >> (y & 63));", "return x >> (y & 63);"),
    (VM, "sra shift amount not masked",
     "return (uint64_t)((int64_t)x >> (y & 63));", "return (uint64_t)((int64_t)x >> y);"),
    (VM, "mulhu drops the carry from the middle",
     "return p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);", "return p11 + (p01 >> 32) + (p10 >> 32);"),
    (VM, "mulhu ignores a middle product",
     "uint64_t mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);",
     "uint64_t mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL);"),
    (VM, "mulhu returns the low half", "return nf_mulhu(x, y);", "return x * y;"),
    (VM, "divs by -1 reaches the signed division",
     "if (y == 0xFFFFFFFFFFFFFFFFULL) { return (uint64_t)0 - x; }\n", ""),
    (VM, "rems by -1 reaches the signed division",
     "if (y == 0xFFFFFFFFFFFFFFFFULL) { return 0; }\n", ""),
    (VM, "divs is unsigned", "return (uint64_t)(sx / sy);", "return x / y;"),
    (VM, "rems is unsigned", "return (uint64_t)(sx % sy);", "return x % y;"),
    (VM, "divs dispatched as something else", "    case 30: /* divs */\n", ""),
    (VM, "sext8 does not extend", "if (v >= 0x80ULL) { return v - 0x100ULL; }", ""),
    (VM, "sext8 threshold off by one", "if (v >= 0x80ULL) {", "if (v > 0x80ULL) {"),
    (VM, "sext16 does not extend", "if (v >= 0x8000ULL) { return v - 0x10000ULL; }", ""),
    (VM, "sext32 does not extend", "if (v >= 0x80000000ULL) { return v - 0x100000000ULL; }", ""),
    (VM, "zext32 keeps the high half", "default: /* 7 */\n        return x & 0xFFFFFFFFULL;", "default: /* 7 */\n        return x;"),
    (VM, "load16 reads one byte", "nf_exec_load(p, s, a, b, imm, 2);", "nf_exec_load(p, s, a, b, imm, 1);"),
    (VM, "load32 reads two bytes", "nf_exec_load(p, s, a, b, imm, 4);", "nf_exec_load(p, s, a, b, imm, 2);"),
    (VM, "store16 writes one byte", "nf_exec_store(p, s, a, b, imm, 2);", "nf_exec_store(p, s, a, b, imm, 1);"),
    (VM, "store32 writes eight bytes", "nf_exec_store(p, s, a, b, imm, 4);", "nf_exec_store(p, s, a, b, imm, 8);"),
    (VM, "mulhu not decoded", "case 28: case 29: case 80: case 81: case 82: case 83: /* alu */", "case 28: case 29: case 81: case 82: case 83: /* alu */"),
    (VM, "narrow memory accepted with an unused field",
     "case 36: case 37: case 38: case 39: /* load, store */\n        return nf_shape_ab_imm(a, b, c);",
     "case 36: case 37: case 38: case 39: /* load, store */\n        return nf_is_reg(a) && nf_is_reg(b);"),
    (CHECK, "startup check ignores the I/O buffer",
     "!nf_region_of(p->io_buf, p->io_cap, &regions[5])", "0"),
    (CHECK, "startup check allows a missing byte host",
     "(p->host_io == NULL && p->granted_len != 0)", "0"),
    (CHECK, "startup check ignores overlaps",
     "return a->start == a->end || b->start == b->end || a->start >= b->end || b->start >= a->end;", "return 1;"),
    (CHECK, "system check ignores other instances",
     "for (x = 0; x < 3; x = x + 1) {", "for (x = 0; x < 0; x = x + 1) {"),
    (CHECK, "system check skips each instance's own rules",
     "if (code != NF_CHECK_OK) {", "if (0) {"),
    (CHECK, "startup check allows a missing host",
     "(p->host == NULL && p->granted_len != 0)", "0"),
    (CHECK, "startup check allows wrapped ranges",
     "return r->end >= r->start;", "return 1;"),
    (CHECK, "startup check allows oversized code",
     "if (p->code_len > NF_MAX_CODE_LEN) {", "if (0) {"),
    (VM, "ovadd only sees one operand", "return ((x ^ r) & (y ^ r)) >> 63;", "return (x ^ r) >> 63;"),
    (VM, "ovadd is not reduced to a bit", "return ((x ^ r) & (y ^ r)) >> 63;", "return (x ^ r) & (y ^ r);"),
    (VM, "ovadd looks at the wrong bit", "return ((x ^ r) & (y ^ r)) >> 63;", "return ((x ^ r) & (y ^ r)) >> 62;"),
    (VM, "ovsub only sees one difference", "return ((x ^ y) & (x ^ r)) >> 63;", "return (x ^ r) >> 63;"),
    (VM, "ovsub uses the wrong operands", "return ((x ^ y) & (x ^ r)) >> 63;", "return ((x ^ y) & (y ^ r)) >> 63;"),
    (VM, "ovsub looks at the wrong bit", "return ((x ^ y) & (x ^ r)) >> 63;", "return ((x ^ y) & (x ^ r)) >> 62;"),
    (VM, "cadd loses Undefined on the left",
     "uint64_t over;\n    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    over = nf_ovadd(x, y);", "uint64_t over;\n    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    over = nf_ovadd(x, y);"),
    (VM, "cadd loses Undefined on the right",
     "uint64_t over;\n    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    over = nf_ovadd(x, y);", "uint64_t over;\n    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    over = nf_ovadd(x, y);"),
    (VM, "csub loses Undefined on the left",
     "uint64_t over;\n    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    over = nf_ovsub(x, y);", "uint64_t over;\n    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    over = nf_ovsub(x, y);"),
    (VM, "csub loses Undefined on the right",
     "uint64_t over;\n    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    over = nf_ovsub(x, y);", "uint64_t over;\n    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    over = nf_ovsub(x, y);"),
    (VM, "cmul loses Undefined on the left",
     "uint64_t hi;\n    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    hi = nf_mulhs", "uint64_t hi;\n    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    hi = nf_mulhs"),
    (VM, "cmul loses Undefined on the right",
     "uint64_t hi;\n    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    hi = nf_mulhs", "uint64_t hi;\n    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }\n    hi = nf_mulhs"),
    (VM, "cadd wraps on overflow", "over = nf_ovadd(x, y);\n    if (over != 0) { return 0x8000000000000000ULL; }\n", "over = nf_ovadd(x, y);\n"),
    (VM, "csub wraps on overflow", "over = nf_ovsub(x, y);\n    if (over != 0) { return 0x8000000000000000ULL; }\n", "over = nf_ovsub(x, y);\n"),
    (VM, "cmul wraps on overflow", "    if (hi != sign) { return 0x8000000000000000ULL; }\n", ""),
    (VM, "cmul reads the wrong sign", "uint64_t sign = (uint64_t)(slo >> 63);", "uint64_t sign = (uint64_t)(slo >> 62);"),
    (VM, "signed high half forgets y", "return hi - hx - hy;", "return hi - hy;"),
    (VM, "signed high half forgets x", "return hi - hx - hy;", "return hi - hx;"),
    (VM, "signed high half uses the wrong operand", "uint64_t hx = (uint64_t)(sx >> 63) & y;", "uint64_t hx = (uint64_t)(sx >> 63) & x;"),
    (VM, "a module trap is not charged",
     "ok = nf_module_on(p, op);\n    if (!ok) {\n        s->fuel = fuel - 1;\n", "ok = nf_module_on(p, op);\n    if (!ok) {\n"),
    (VM, "module off still runs floats",
     "return (on & NF_MODULE_F64) != 0;", "return 1;"),
    (VM, "module check reads the wrong bit",
     "return (on & NF_MODULE_F64) != 0;", "return (on & NF_MODULE_Q64) != 0;"),
    (VM, "module check starts one opcode late",
     "    if (op < 96) {\n        return 1;\n    }\n    on = p->modules;", "    if (op < 97) {\n        return 1;\n    }\n    on = p->modules;"),
    (VM, "fadd subtracts", "v = dx + dy;", "v = dx - dy;"),
    (VM, "fsub adds", "v = dx - dy;", "v = dx + dy;"),
    (VM, "fmul divides", "v = dx * dy;", "v = dx / dy;"),
    (VM, "fdiv multiplies", "v = dx / dy;", "v = dx * dy;"),
    (VM, "NaN payload escapes", "return 0x7FF8000000000000ULL;", "return r;"),
    (VM, "infinity taken for a NaN",
     "if ((r & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) {", "if ((r & 0x7FFFFFFFFFFFFFFFULL) >= 0x7FF0000000000000ULL) {"),
    (VM, "f32 NaN payload escapes", "return 0x7FC00000u;", "return r;"),
    (VM, "comparison sees infinity as a NaN",
     "return (x & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL;", "return (x & 0x7FFFFFFFFFFFFFFFULL) >= 0x7FF0000000000000ULL;"),
    (VM, "comparison ignores a NaN on the right",
     "    nan = nf_is_nan(y);\n    if (nan) { return 0; }\n", ""),
    (VM, "negative floats sort as positive", "return (uint64_t)0 - m;", "return m;"),
    (VM, "flt is fle", "if ((int64_t)kx < (int64_t)ky) { return 1; }", "if ((int64_t)kx <= (int64_t)ky) { return 1; }"),
    (VM, "fle is flt", "if ((int64_t)kx <= (int64_t)ky) { return 1; }", "if ((int64_t)kx < (int64_t)ky) { return 1; }"),
    (VM, "flt compares unsigned", "if ((int64_t)kx < (int64_t)ky) { return 1; }", "if (kx < ky) { return 1; }"),
    (VM, "negative and positive zero differ", "uint64_t m = x & 0x7FFFFFFFFFFFFFFFULL;\n    if (x >= 0x8000000000000000ULL) {\n        return (uint64_t)0 - m;", "uint64_t m = x & 0x7FFFFFFFFFFFFFFFULL;\n    if (x >= 0x8000000000000000ULL) {\n        return (uint64_t)0 - m - 1;"),
    (VM, "ftoi of a NaN is not 0", "    if (nan) {\n        return 0;\n    }\n    if (e < 1023ULL)", "    if (e < 1023ULL)"),
    (VM, "ftoi loses values just above 1", "if (e < 1023ULL) {", "if (e < 1024ULL) {"),
    (VM, "ftoi saturates one exponent late", "if (e >= 1086ULL) {", "if (e >= 1087ULL) {"),
    (VM, "ftoi saturates one exponent early", "if (e >= 1086ULL) {", "if (e >= 1085ULL) {"),
    (VM, "ftoi saturates to the wrong end", "if (x < 0x8000000000000000ULL) { return 0x7FFFFFFFFFFFFFFFULL; }", "if (x >= 0x8000000000000000ULL) { return 0x7FFFFFFFFFFFFFFFULL; }"),
    (VM, "ftoi drops the implicit bit", "uint64_t m = fr + 0x10000000000000ULL;", "uint64_t m = fr;"),
    (VM, "ftoi ignores the sign", "    return (uint64_t)0 - v;\n}\n\nstatic uint64_t nf_ftoi", "    return v;\n}\n\nstatic uint64_t nf_ftoi"),
    (VM, "ftoi shift boundary off by one", "if (e < 1075ULL) {", "if (e < 1074ULL) {"),
    (VM, "itof treats the top half as unsigned", "int32_t hi = (int32_t)(x >> 32);", "uint32_t hi = (uint32_t)(x >> 32);"),
    (VM, "itof treats the low half as signed", "uint32_t lo = (uint32_t)x;\n    double dh", "int32_t lo = (int32_t)x;\n    double dh"),
    (VM, "stof reads the top half", "uint32_t lo = (uint32_t)x;\n    float f;", "uint32_t lo = (uint32_t)(x >> 32);\n    float f;"),
    (VM, "ftos leaves the sign in the top half", "    return (uint64_t)r;\n}\n\nstatic uint64_t nf_stof", "    return (uint64_t)(int64_t)(int32_t)r;\n}\n\nstatic uint64_t nf_stof"),
    (VM, "fsqrt returns its input", "v = nf_sqrt_raw(d);", "v = d;"),
    ("src/nf_sqrt.c", "the square root is not one", "return NF_SQRT(x);", "return x + x;"),
    (VM, "float comparison dispatched as fun1", "} else if (op < 104) {\n        nf_exec_fcmp", "} else if (op < 102) {\n        nf_exec_fcmp"),
    (VM, "float register operand not checked", "case 100: case 101: case 102: /* float comparison */\n        return nf_shape_abc(a, b, c, imm);", "case 100: case 101: case 102: /* float comparison */\n        return nf_is_zero(imm);"),
    (VM, "fsqrt accepts a third operand", "case 104: case 105: case 106: case 107: case 108: /* fsqrt, conversions */\n        return nf_shape_ab(a, b, c, imm);", "case 104: case 105: case 106: case 107: case 108: /* fsqrt, conversions */\n        return nf_shape_abc(a, b, c, imm);"),
]

# Bugs in the VM that the proofs about the C must reject. Separate from C_MUTANTS, which
# the tests must catch, because a proof that still went through with one of these in
# place would say nothing about the code.
C_PROOF_MUTANTS = [
    ("bounds check ignores the access width",
     "if (ea > p->mem_size - n) {", "if (ea > p->mem_size) {"),
    ("store writes one byte too many",
     "while (i < n) {\n        p->mem[ea + i] = (uint8_t)", "while (i <= n) {\n        p->mem[ea + i] = (uint8_t)"),
    ("capability table not consulted",
     "    if (held == 0) {\n        s->status = NF_TRAP_BAD_CAP;\n        return;\n    }\n    host = p->host;",
     "    host = p->host;"),
    ("hostio skips the capability check",
     "    held = table[imm];\n    if (held == 0) {\n        s->status = NF_TRAP_BAD_CAP;\n        return;\n    }\n    ok = nf_in_bounds(p, in_addr",
     "    held = table[imm];\n    ok = nf_in_bounds(p, in_addr"),
    ("hostio skips the input bounds check",
     "ok = nf_in_bounds(p, in_addr, in_len);", "ok = 1;"),
    ("hostio skips the output bounds check",
     "ok = nf_in_bounds(p, out_addr, out_limit);", "ok = 1;"),
    ("hostio allows input larger than the buffer",
     "if (in_len > io_cap) {", "if (0) {"),
    ("hostio trusts the length the host claims",
     "if (n > out_limit) {", "if (0) {"),
    ("hostio copies one byte too few in",
     "uint8_t b = p->mem[ea + i];\n        p->io_buf[i] = b;\n        i = i + 1;",
     "uint8_t b = p->mem[ea + i];\n        if (i + 1 < n) { p->io_buf[i] = b; }\n        i = i + 1;"),
    ("hostio forgets the returned length",
     "s->regs[1] = n;\n", ""),
    ("checks one capability, calls another",
     "r = host(ctx, imm, a0, a1);", "r = host(ctx, 0, a0, a1);"),
    ("jump target not checked",
     "if (target < p->code_len) {", "if (target < p->code_len || target >= p->code_len) {"),
    ("fuel not charged",
     "s->fuel = fuel - price;\n", ""),
    ("illegal instruction not charged",
     "ok = nf_canonical(op, a, b, c, imm);\n    if (!ok) {\n        s->fuel = fuel - 1;\n", "ok = nf_canonical(op, a, b, c, imm);\n    if (!ok) {\n"),
    ("bad pc not charged",
     "s->fuel = fuel - 1;\n        s->status = NF_TRAP_BAD_PC;", "s->status = NF_TRAP_BAD_PC;"),
    ("the last unit of fuel is refused",
     "if (fuel < price) {", "if (fuel <= price) {"),
    ("an instruction costs 2",
     "    (void)op;\n    return 1;", "    (void)op;\n    return 2;"),
    ("slt compares unsigned",
     "if ((int64_t)x < (int64_t)y) { return 1; }", "if (x < y) { return 1; }"),
    ("sra is a logical shift",
     "return (uint64_t)((int64_t)x >> (y & 63));", "return x >> (y & 63);"),
    ("mulhu drops the carry from the middle",
     "return p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);", "return p11 + (p01 >> 32) + (p10 >> 32);"),
    ("divs by -1 reaches the signed division",
     "if (y == 0xFFFFFFFFFFFFFFFFULL) { return (uint64_t)0 - x; }\n", ""),
    ("sext8 threshold off by one", "if (v >= 0x80ULL) {", "if (v > 0x80ULL) {"),
    ("load32 reads two bytes", "nf_exec_load(p, s, a, b, imm, 4);", "nf_exec_load(p, s, a, b, imm, 2);"),
    ("decoder accepts a non-canonical load",
     "if (!nf_is_reg(b)) { return 0; }\n    return nf_is_zero(c);",
     "if (!nf_is_reg(b)) { return 0; }\n    return 1;"),
    ("ovadd only sees one operand", "return ((x ^ r) & (y ^ r)) >> 63;", "return (x ^ r) >> 63;"),
    ("cadd wraps on overflow", "over = nf_ovadd(x, y);\n    if (over != 0) { return 0x8000000000000000ULL; }\n", "over = nf_ovadd(x, y);\n"),
    ("cmul wraps on overflow", "    if (hi != sign) { return 0x8000000000000000ULL; }\n", ""),
    ("signed high half forgets x", "return hi - hx - hy;", "return hi - hx;"),
    ("ovsub uses the wrong operands", "return ((x ^ y) & (x ^ r)) >> 63;", "return ((x ^ y) & (y ^ r)) >> 63;"),
    ("module off still runs floats",
     "return (on & NF_MODULE_F64) != 0;", "return 1;"),
    ("fadd subtracts", "v = dx + dy;", "v = dx - dy;"),
    ("NaN payload escapes", "return 0x7FF8000000000000ULL;", "return r;"),
    ("comparison ignores a NaN on the right",
     "    nan = nf_is_nan(y);\n    if (nan) { return 0; }\n", ""),
    ("flt is fle", "if ((int64_t)kx < (int64_t)ky) { return 1; }", "if ((int64_t)kx <= (int64_t)ky) { return 1; }"),
    ("ftoi saturates one exponent late", "if (e >= 1086ULL) {", "if (e >= 1087ULL) {"),
    ("itof treats the top half as unsigned", "int32_t hi = (int32_t)(x >> 32);", "uint32_t hi = (uint32_t)(x >> 32);"),
    ("fsqrt returns its input", "v = nf_sqrt_raw(d);", "v = d;"),
]

# (file, rule removed, text, replacement, the proof file that must stop compiling)
# These keep the form of the check they break. The proof scripts match that form, so
# writing `true && ...` fails for that reason alone, whatever the theorem needs.
SPEC_MUTANTS = [
    (STEP, "stores skip the bounds check",
     "      if in_bounds p ea (width_bytes wd)\n      then (goto p r (mem_write",
     "      if true\n      then (goto p r (mem_write", "Theorems"),
    (STEP, "writes one byte too many",
     "if (a <=? x) && (x <? a + n)", "if (a <=? x) && (x <? a + n + 1)", "Theorems"),
    (STEP, "loads skip the bounds check",
     "      if in_bounds p ea (width_bytes wd)\n      then (next a",
     "      if true\n      then (next a", "Theorems"),
    (STEP, "out-of-bounds load copies a byte, then traps",
     "      then (next a (load_le m ea (width_nat wd)), w)\n      else (with_stat s (Trapped MemFault), w)",
     "      then (next a (load_le m ea (width_nat wd)), w)\n"
     "      else (mkState (set_reg r a (m ea)) m (pc s) (fuel s) (Trapped MemFault), w)", "Theorems"),
    (STEP, "capability table not consulted",
     "if granted p cap\n", "if true\n", "Theorems"),
    (STEP, "host call on a data instruction",
     "| Jmp t => (goto p r m s t, w)",
     "| Jmp t => (goto p r m s t, snd (h_word host 0 0 0 w))", "Theorems"),
    (STEP, "goto not checked",
     "if (0 <=? t) && (t <? code_len p)\n", "if true\n", "Theorems"),
    (STEP, "negative jump target allowed",
     "if (0 <=? t) && (t <? code_len p)\n", "if (t <? code_len p)\n", "Theorems"),
    (STEP, "fuel not charged",
     "let s1 := mkState (regs s) (mem s) (pc s) (fuel s - step_cost p (pc s)) Running in",
     "let s1 := mkState (regs s) (mem s) (pc s) (fuel s) Running in", "Theorems"),
    (STEP, "charges 1 whatever the instruction costs",
     "let s1 := mkState (regs s) (mem s) (pc s) (fuel s - step_cost p (pc s)) Running in",
     "let s1 := mkState (regs s) (mem s) (pc s) (fuel s - 1) Running in", "Theorems"),
    (STEP, "runs an instruction it cannot pay for",
     "if fuel s <? step_cost p (pc s) then (with_stat s OutOfFuel, w)",
     "if fuel s <=? 0 then (with_stat s OutOfFuel, w)", "Theorems"),
    ("theories/Machine.v", "an instruction can be free",
     "Definition opcode_cost (op : Z) : Z := 1.", "Definition opcode_cost (op : Z) : Z := 0.", "Machine"),
    (STEP, "a step overwrites every instance",
     "(fun j => if j =? i then s' else ss j, w')", "(fun j => s', w')", "Theorems"),
    (STEP, "ungranted call reads the host into r0",
     "(goto p (set_reg r 0 ret) m s (pc s + 1), w')\n      else (with_stat s (Trapped BadCap), w)",
     "(goto p (set_reg r 0 ret) m s (pc s + 1), w')\n      else let (ret, _) := h_word host cap (r 1) (r 2) w in "
     "(with_stat (mkState (set_reg r 0 ret) m (pc s) (fuel s) (stat s)) (Trapped BadCap), w)", "Isolation"),
    (STEP, "checks one capability, calls another",
     "let (ret, w') := h_word host cap (r 1) (r 2) w in", "let (ret, w') := h_word host 0 (r 1) (r 2) w in", "Isolation"),
    (STEP, "hostio ignores the capability table",
     "if negb (granted p cap) then", "if false then", "Theorems"),
    (STEP, "hostio skips the bounds checks",
     "in_bounds p (r 1) (r 2) && in_bounds p (r 3) (r 4))", "in_bounds p 0 0 && in_bounds p 0 0)", "Theorems"),
    (STEP, "hostio does not check the output range",
     "in_bounds p (r 1) (r 2) && in_bounds p (r 3) (r 4))", "in_bounds p (r 1) (r 2) && in_bounds p (r 1) (r 2))", "Theorems"),
    (STEP, "hostio does not check the input range",
     "in_bounds p (r 1) (r 2) && in_bounds p (r 3) (r 4))", "in_bounds p (r 3) (r 4) && in_bounds p (r 3) (r 4))", "Isolation"),
    (STEP, "hostio trusts the length the host claims",
     "if r 4 <? n then (with_stat s (Trapped HostFault), w')", "if false then (with_stat s (Trapped HostFault), w')", "Theorems"),
    (STEP, "hostio ignores the buffer size",
     "else if negb ((r 2 <=? io_cap p) && (r 4 <=? io_cap p))", "else if false", "Isolation"),
    (STEP, "hostio gives the host the wrong input",
     "(read_bytes m (r 1) (Z.to_nat (r 2)))", "(read_bytes m (r 3) (Z.to_nat (r 2)))", "Isolation"),
    (STEP, "hostio writes past what the host returned",
     "if (a <=? x) && (x <? a + Z.of_nat (length bs))", "if (a <=? x) && (x <? a + Z.of_nat (length bs) + 1)", "Theorems"),
    (STEP, "hostio stops writing bytes",
     "then nth (Z.to_nat (x - a)) bs 0 mod 256", "then nth (Z.to_nat (x - a)) bs 0", "Invariants"),
    (MACHINE, "hostio accepts an unused field",
     "if is_zero a && is_zero b && is_zero c then Some (HostIo imm) else None",
     "if is_zero a && is_zero b then Some (HostIo imm) else None", "Encoding"),
    (STEP, "64-bit load reads 16 bytes",
     "match w with W8 => 1 | W16 => 2 | W32 => 4 | W64 => 8 end.\n\nFixpoint",
     "match w with W8 => 1 | W16 => 2 | W32 => 4 | W64 => 16 end.\n\nFixpoint", "Isolation"),
    (STEP, "registers stop wrapping",
     "then wrap v else r x", "then v else r x", "Invariants"),
    (STEP, "memory stops holding bytes",
     "then (v / 2 ^ (8 * (x - a))) mod 256", "then (v / 2 ^ (8 * (x - a)))", "Invariants"),
    (STEP, "slt compares unsigned",
     "| Slt => if to_signed x <? to_signed y then 1 else 0", "| Slt => if x <? y then 1 else 0", "Examples"),
    (STEP, "sra is a logical shift",
     "| Sra => Z.shiftr (to_signed x) (y mod 64)", "| Sra => Z.shiftr x (y mod 64)", "Examples"),
    (STEP, "sra shift amount not masked",
     "| Sra => Z.shiftr (to_signed x) (y mod 64)", "| Sra => Z.shiftr (to_signed x) y", "Examples"),
    (STEP, "mulhu returns the low half", "| Mulhu => x * y / 2 ^ 64", "| Mulhu => x * y", "Examples"),
    (STEP, "sign extension does not extend", "if v <? 2 ^ (n - 1) then v else v - 2 ^ n.", "v.", "Examples"),
    (STEP, "zext32 keeps the high half", "| Zext32 => x mod 2 ^ 32", "| Zext32 => x", "Examples"),
    (STEP, "divs rounds down",
     "(next a (Z.quot (to_signed (r b)) (to_signed (r c))), w)", "(next a (to_signed (r b) / to_signed (r c)), w)", "Examples"),
    (STEP, "rems takes the sign of the divisor",
     "(next a (Z.rem (to_signed (r b)) (to_signed (r c))), w)", "(next a (to_signed (r b) mod to_signed (r c)), w)", "Examples"),
    (STEP, "divs does not trap on zero",
     "| Divs a b c =>\n      if r c =? 0 then", "| Divs a b c =>\n      if false then", "Examples"),
    (STEP, "32-bit access charged for 8 bytes",
     "match w with W8 => 1 | W16 => 2 | W32 => 4 | W64 => 8 end.\n\nDefinition width_nat",
     "match w with W8 => 1 | W16 => 2 | W32 => 8 | W64 => 8 end.\n\nDefinition width_nat", "Isolation"),
    (MACHINE, "non-canonical load16 accepted",
     "if is_reg a && is_reg b && is_zero c then Some (Load W16 a b imm) else None",
     "if is_reg a && is_reg b then Some (Load W16 a b imm) else None", "Encoding"),
    (MACHINE, "non-canonical extension accepted",
     "if is_reg a && is_reg b && is_zero c && is_zero imm then Some (Ext Sext8 a b) else None",
     "if is_reg a && is_reg b && is_zero c then Some (Ext Sext8 a b) else None", "Encoding"),
    (STEP, "add subtracts",
     "| Add => x + y", "| Add => x - y", "Examples"),
    (STEP, "shift amount not masked",
     "Z.shiftl x (y mod 64)", "Z.shiftl x y", "Examples"),
    (STEP, "immediate not sign extended",
     "if imm <? 2147483648 then imm else imm - 4294967296", "imm", "Examples"),
    (MACHINE, "halt accepts any immediate",
     "if is_reg a && is_zero b && is_zero c && is_zero imm then Some (Halt a) else None",
     "if is_reg a && is_zero b && is_zero c then Some (Halt a) else None", "Encoding"),
    (MACHINE, "a second opcode for halt",
     "  else if op =? 2 then\n",
     "  else if op =? 65 then\n    if is_reg a && is_zero b && is_zero c && is_zero imm then Some (Halt a) else None\n"
     "  else if op =? 2 then\n", "Encoding"),
    (MACHINE, "non-canonical load accepted",
     "if is_reg a && is_reg b && is_zero c then Some (Load W8 a b imm) else None",
     "if is_reg a && is_reg b then Some (Load W8 a b imm) else None", "Encoding"),
    (MACHINE, "immediate bytes overlap",
     "b4 + 256 * b5 + 65536 * b6", "b4 + 128 * b5 + 65536 * b6", "Encoding"),
    (STEP, "Undefined does not spread from the left",
     "if (x =? undefined_word) || (y =? undefined_word) ||", "if (y =? undefined_word) ||", "Examples"),
    (STEP, "Undefined does not spread from the right",
     "if (x =? undefined_word) || (y =? undefined_word) ||", "if (x =? undefined_word) ||", "Examples"),
    (STEP, "a large result is not Undefined",
     "(2 ^ 63 <=? s)\n  then undefined_word", "(2 ^ 64 <=? s)\n  then undefined_word", "Examples"),
    (STEP, "a large negative result is not Undefined",
     "(s <=? - 2 ^ 63) ||", "(s <=? - 2 ^ 64) ||", "Examples"),
    (STEP, "cmul adds", "checked x y (to_signed x * to_signed y)", "checked x y (to_signed x + to_signed y)", "Examples"),
    (STEP, "csub adds", "checked x y (to_signed x - to_signed y)", "checked x y (to_signed x + to_signed y)", "Examples"),
    (STEP, "the wrong word is Undefined", "Definition undefined_word : Z := 2 ^ 63.", "Definition undefined_word : Z := 2 ^ 63 - 1.", "Examples"),
    (MACHINE, "the module check lets everything through",
     "if op <? 96 then true else negb (Z.land ms module_f64 =? 0).",
     "if op <? 96 then true else negb (Z.land ms module_f64 =? 1).", "Isolation"),
    (MACHINE, "the f64 opcodes start above the module check",
     "if op <? 96 then true else", "if op <? 97 then true else", "Isolation"),
    (MACHINE, "fetch does not ask about modules",
     "if module_on (modules p) (b 0)\n  then", "if true\n  then", "Isolation"),
    (MACHINE, "fsqrt accepts a third operand",
     "if is_reg a && is_reg b && is_zero c && is_zero imm then Some (FUn FSqrt a b) else None",
     "if is_reg a && is_reg b && is_zero imm then Some (FUn FSqrt a b) else None", "Encoding"),
    (MACHINE, "fadd has no register check",
     "if regs3 a b c && is_zero imm then Some (FBin FAdd a b c) else None",
     "if is_zero imm then Some (FBin FAdd a b c) else None", "Encoding"),
    (STEP, "a float result skips the wrap",
     "| FBin f a b c => (next a (fbin_eval fo f (r b) (r c)), w)",
     "| FBin f a b c => (goto p (fun x => if x =? a then fbin_eval fo f (r b) (r c) else r x) m s (pc s + 1), w)", "Isolation"),
    (STEP, "a float instruction changes memory",
     "| FCmp f a b c => (next a (fcmp_eval f (r b) (r c)), w)",
     "| FCmp f a b c => (goto p (set_reg r a (fcmp_eval f (r b) (r c))) (mem_write m (r b) 1 0) s (pc s + 1), w)", "Theorems"),
    (STEP, "ftoi depends on the float functions",
     "| FToI => f_to_long x", "| FToI => f_sqrt fo x", "Examples"),
    (STEP, "comparison ignores NaN",
     "if f_is_nan x || f_is_nan y then 0\n  else", "if f_is_nan x && f_is_nan y then 0\n  else", "Examples"),
    (STEP, "zeros sort apart",
     "if x <? 2 ^ 63 then f_low63 x else - f_low63 x.", "if x <? 2 ^ 63 then f_low63 x else - f_low63 x - 1.", "Examples"),
    ("theories/FloatSpec.v", "a NaN result is not canonicalised",
     "then Int64.repr 9221120237041090560 else r.", "then r else r.", "FloatSpec"),
]


FILE_MUTANTS = [
    (VM, "system run drops the last entry", "while (k < sched_len) {", "while (k + 1 < sched_len) {"),
    (VM, "system run repeats an entry", "uint64_t i = sched[k];", "uint64_t i = sched[0];"),
    (VM, "system run ignores a missing instance", "if (r != 0) {\n            return 1;\n        }\n        k = k + 1;", "k = k + 1;"),
    (FILE, "loader reads a header that is not there",
     "if (len < NF_HEADER_BYTES) {", "if (0) {"),
    (FILE, "loader ignores the magic",
     "if (word != NF_FILE_MAGIC) {", "if (0) {"),
    (FILE, "loader ignores the version",
     "if (word != NF_FILE_VERSION) {", "if (0) {"),
    (FILE, "loader ignores the code limit", "if (limit < n) {", "if (0) {"),
    (FILE, "loader ignores the memory limit", "if (limit < m) {", "if (0) {"),
    (FILE, "loader ignores the I/O limit", "if (limit < io) {", "if (0) {"),
    (FILE, "loader ignores the capability limit", "if (limit < c) {", "if (0) {"),
    (FILE, "loader ignores what modules the host offers", "if ((o & limit) != o) {", "if (0) {"),
    (FILE, "loader loses the modules", "out->modules = o;\n", ""),
    (FILE, "loader reads the modules from the wrong field", "o = nf_le64(file, 48);", "o = nf_le64(file, 40);"),
    ("tools/nfrun.c", "runner offers modules it does not have",
     "lim.allow_modules = NF_MODULES_BUILT;", "lim.allow_modules = 0xffffffffffffffffULL;"),
    (FILE, "loader allows more data than memory", "if (m < d) {", "if (0) {"),
    (FILE, "capability count multiplied, so it can wrap",
     "if (body / 4 < c) {", "if (body < 4 * c) {"),
    (FILE, "code length multiplied, so it can wrap",
     "if (rest / 8 < n) {", "if (rest < 8 * n) {"),
    (FILE, "loader allows trailing bytes",
     "if (d != rest - 8 * n) {", "if (d > rest - 8 * n) {"),
    (FILE, "loader allows a duplicate capability", "if (a >= b) {", "if (a > b) {"),
    (FILE, "loader does not check capability order",
     "sorted = nf_caps_sorted(file, c);", "sorted = 1;"),
    (FILE, "capabilities read at the wrong stride",
     "nf_le32(f, NF_HEADER_BYTES + 4 * k)", "nf_le32(f, NF_HEADER_BYTES + 8 * k)"),
    (FILE, "top byte of a word misread", "16777216 * b3", "65536 * b3"),
    (FILE, "top half of a size ignored", "lo + 4294967296ULL * hi", "lo"),
    (FILE, "code offset wrong",
     "out->code_off = NF_HEADER_BYTES + 4 * c;", "out->code_off = NF_HEADER_BYTES;"),
    (FILE, "grant ignores what the host allows", "if (held == 0) {", "if (0) {"),
    (FILE, "grant reads one past the table",
     "if (cap >= table_len) {", "if (cap > table_len) {"),
    (FILE, "grant gives every capability", "granted[i] = 0;", "granted[i] = 1;"),
    (FILE, "grant gives nothing", "granted[cap] = 1;", "granted[cap] = 0;"),
    (FILE, "memory not cleared after the data", "mem[i] = 0;", "mem[i] = 1;"),
    (FILE, "data copied from the wrong place",
     "file[data_off + i]", "file[data_off + i - i]"),
    (NFAS, "assembler has the wrong opcode for and", '{"and", 19, S_ABC}', '{"and", 20, S_ABC}'),
    (NFAS, "assembler takes any immediate as signed",
     "if (neg ? v > (uint64_t)(-MAX_IMM_NEG) : v > (uint64_t)MAX_IMM_POS) {", "if (v > MAX_U32) {"),
    (NFAS, "assembler does not request capabilities", "note_cap(imm);", ""),
    (NFAS, "assembler does not sort capabilities", "sort_caps();\n\n", "\n"),
    (NFAS, "code label is a byte offset, not an instruction",
     "section == SEC_CODE ? code.len / 8 : data.len", "section == SEC_CODE ? code.len : data.len"),
    (NFRUN, "runner ignores the host's refusal",
     "r = nf_grant(file, &img, allow, granted, TABLE_LEN);\n    if (r != NF_FILE_OK) {",
     "r = nf_grant(file, &img, allow, granted, TABLE_LEN);\n    if (0) {"),
    (NFRUN, "runner has no memory limit", "lim.max_mem = DEFAULT_MAX_MEM;", "lim.max_mem = ~0ULL;"),
]

# The same edits as FILE_MUTANTS, for the reason given in main().
FILE_PROOF_MUTANTS = [
    ("system run drops the last entry", "while (k < sched_len) {", "while (k + 1 < sched_len) {"),
    ("system run repeats an entry", "uint64_t i = sched[k];", "uint64_t i = sched[0];"),
    ("loader reads a header that is not there", "if (len < NF_HEADER_BYTES) {", "if (0) {"),
    ("loader ignores the memory limit", "if (limit < m) {", "if (0) {"),
    ("loader ignores what modules the host offers", "if ((o & limit) != o) {", "if (0) {"),
    ("loader loses the modules", "out->modules = o;\n", ""),
    ("loader allows more data than memory", "if (m < d) {", "if (0) {"),
    ("capability count multiplied, so it can wrap", "if (body / 4 < c) {", "if (body < 4 * c) {"),
    ("loader allows trailing bytes", "if (d != rest - 8 * n) {", "if (d > rest - 8 * n) {"),
    ("loader allows a duplicate capability", "if (a >= b) {", "if (a > b) {"),
    ("grant ignores what the host allows", "if (held == 0) {", "if (0) {"),
    ("grant gives every capability", "granted[i] = 0;", "granted[i] = 1;"),
    ("memory not cleared after the data", "mem[i] = 0;", "mem[i] = 1;"),
]

FILE_SPEC_MUTANTS = [
    (FILE_SPEC, "parse ignores the magic",
     "  if negb (le32 f 0 =? magic) then Rejected BadMagic else\n", "", "File"),
    (FILE_SPEC, "parse ignores the memory limit",
     "  if max_mem l <? m then Rejected TooLarge else\n", "", "File"),
    (FILE_SPEC, "parse allows more data than memory",
     "  if m <? d then Rejected BadData else\n", "", "File"),
    (FILE_SPEC, "parse allows trailing bytes",
     "  if negb (d =? rest - 8 * n) then Rejected BadLength else\n", "", "File"),
    (FILE_SPEC, "parse does not check capability order",
     "  if negb (caps_sorted f c) then Rejected BadCaps else\n", "", "File"),
    (FILE_SPEC, "a loaded program holds every capability",
     "(requested f i) (i_io_cap i) (i_modules i).", "(fun _ => true) (i_io_cap i) (i_modules i).", "File"),
    (FILE_SPEC, "parse ignores what modules the host offers",
     "  if negb (Z.land o (allow_modules l) =? o) then Rejected BadModules else\n", "", "File"),
    (FILE_SPEC, "a loaded program gets modules it did not ask for",
     "(requested f i) (i_io_cap i) (i_modules i).", "(requested f i) (i_io_cap i) 3.", "File"),
    (FILE_SPEC, "a loaded program gets the wrong code",
     "(fun x => byte_at f (code_off i + x))", "(fun x => byte_at f x)", "File"),
]


# A timeout counts as caught, so this must be well above a clean run of the suite, about 5
# minutes. Below that, a bug only the last test can see would be reported caught by the clock.
TEST_LIMIT = 1200


def run(cmd, cwd, timeout):
    """Returns (exit code or None on timeout, output)."""
    proc = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, start_new_session=True)
    try:
        out, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        return None, ""
    return proc.returncode, out


def first_error(out):
    for line in out.splitlines():
        if "FAIL" in line or "Error" in line or "error:" in line:
            return line.strip()[:80]
    return "non-zero exit"


def apply(path, old, new):
    with open(path, encoding="utf8") as f:
        text = f.read()
    if text.count(old) != 1:
        raise SystemExit(f"mutation does not apply exactly once in {path}: {old!r}")
    with open(path, "w", encoding="utf8") as f:
        f.write(text.replace(old, new))
    return text


def compile_theories(work):
    """Returns the name of the first theory that fails, or None."""
    for name in THEORIES:
        code, _ = run(["rocq", "compile", "-Q", "theories", "NanoFahr", f"theories/{name}.v"], work, 300)
        if code != 0:
            return name
    return None


def main():
    # A proof script also fails on a harmless edit, so a C proof failing does not show
    # the theorem would be false. A test failing on the same edit does: the binary and
    # the model disagree on a concrete input, and the specification is an exact next state.
    behavioural = {(old, new) for _, _, old, new in C_MUTANTS + FILE_MUTANTS}
    for name, old, new in C_PROOF_MUTANTS + FILE_PROOF_MUTANTS:
        if (old, new) not in behavioural:
            print(f"FAIL C proof mutant has no twin in C_MUTANTS: {name}")
            return 1

    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    scratch = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp(prefix="nf_mutation")
    work = os.path.join(scratch, "work")
    shutil.rmtree(work, ignore_errors=True)
    shutil.copytree(root, work, ignore=shutil.ignore_patterns(".git", "build", "*.vo", "*.vos", "*.vok", "*.glob", ".*.aux"))

    # Without this, proofs that were already broken would make every spec mutant
    # look caught.
    code, out = run(["make", "-j4", "all"], work, 1500)
    if code != 0:
        print(f"FAIL baseline: proofs and tests must pass first: {first_error(out)}")
        return 1
    print("baseline: proofs, axiom check and tests all pass", flush=True)

    survived = []

    def report(kind, name, caught, why):
        print(f"{'caught  ' if caught else 'SURVIVED'} {kind}: {name}" + (f"  [{why}]" if why else ""), flush=True)
        if not caught:
            survived.append(f"{kind}: {name}")

    # Faults in the checks themselves.
    conf = ["python3", "tests/conformance.py", "--ref", "build/nf_ref", "--vm", "build/nf_run"]
    code, _ = run(conf + ["--count", "0"], work, 120)
    report("check", "coverage rejects a run with no random programs", code == 1, "")
    code, _ = run(conf + ["--loops", "0"], work, 120)
    report("check", "coverage rejects a run with no long programs", code == 1, "")
    interp = os.path.join(work, "build/interp.c.lines")
    with open(interp) as f:
        saved_lines = f.read()
    with open(interp, "w") as f:
        f.write("")
    code, _ = run(["make", "interp"], work, 120)
    report("check", "interpreter step rejects an empty vector list", code != 0, "")
    with open(interp, "w") as f:
        f.write(saved_lines)
    path = os.path.join(work, "theories/Encoding.v")
    original = apply(path, "Proof. unfold is_byte, imm_of_bytes. intros. lia. Qed.", "Proof. Admitted.")
    code, _ = run(["make", "check-axioms"], work, 300)
    report("check", "axiom check rejects an unfinished proof", code != 0, "")
    with open(path, "w", encoding="utf8") as f:
        f.write(original)
    if compile_theories(work) is not None:
        print("FAIL could not restore the proofs in the scratch copy")
        return 1

    for rel, name, old, new in C_MUTANTS + FILE_MUTANTS:
        path = os.path.join(work, rel)
        original = apply(path, old, new)
        code, out = run(["make", "test"], work, TEST_LIMIT)
        caught = code != 0
        why = "" if not caught else ("timed out" if code is None else first_error(out))
        report(os.path.basename(rel), name, caught, why)
        with open(path, "w", encoding="utf8") as f:
            f.write(original)

    for rel, name, old, new, expected in SPEC_MUTANTS + FILE_SPEC_MUTANTS:
        path = os.path.join(work, rel)
        original = apply(path, old, new)
        failed_in = compile_theories(work)
        report("spec", f"{name} -> {expected}", failed_in == expected,
               "" if failed_in == expected else f"failed in {failed_in}, expected {expected}")
        with open(path, "w", encoding="utf8") as f:
            f.write(original)

    for name, old, new in C_PROOF_MUTANTS:
        path = os.path.join(work, VM)
        original = apply(path, old, new)
        code, out = run(["make", "-j4", "c-proofs"], work, 900)
        report("c proof", name, code != 0, first_error(out) if code != 0 else "")
        with open(path, "w", encoding="utf8") as f:
            f.write(original)
    for name, old, new in FILE_PROOF_MUTANTS:
        path = os.path.join(work, VM if name.startswith("system run") else FILE)
        original = apply(path, old, new)
        code, out = run(["make", "-j4", "c-proofs"], work, 900)
        report("file proof", name, code != 0, first_error(out) if code != 0 else "")
        with open(path, "w", encoding="utf8") as f:
            f.write(original)
    code, out = run(["make", "-j4", "c-proofs"], work, 900)
    if code != 0:
        print(f"FAIL C proofs do not pass after restoring the sources: {first_error(out)}")
        return 1

    # An unfinished C proof compiles, so only the axiom check can catch it.
    path = os.path.join(work, "theories/vst/Rep.v")
    original = apply(path, "Proof. reflexivity. Qed.\n\nLemma mem_size_range",
                     "Proof. Admitted.\n\nLemma mem_size_range")
    code, _ = run(["make", "-j4", "check-axioms"], work, 900)
    report("check", "C axiom check rejects an unfinished proof", code != 0, "")
    with open(path, "w", encoding="utf8") as f:
        f.write(original)
    code, out = run(["make", "-j4", "check-axioms"], work, 900)
    if code != 0:
        print(f"FAIL axiom check does not pass after restoring: {first_error(out)}")
        return 1

    path = os.path.join(work, "theories/vst/FileLoad.v")
    original = apply(path, "Proof. intro. unfold F.file_len. rewrite Zlength_correct. reflexivity. Qed.",
                     "Proof. Admitted.")
    code, _ = run(["make", "-j4", "check-axioms"], work, 900)
    report("check", "C axiom check rejects an unfinished loader proof", code != 0, "")
    with open(path, "w", encoding="utf8") as f:
        f.write(original)
    code, out = run(["make", "-j4", "check-axioms"], work, 900)
    if code != 0:
        print(f"FAIL axiom check does not pass after restoring the loader: {first_error(out)}")
        return 1

    # Everything restored, so the suite must pass again. This also shows the mutants
    # above were not caught merely because something had been left broken.
    if compile_theories(work) is not None:
        print("FAIL proofs do not pass after restoring the scratch copy")
        return 1
    code, out = run(["make", "test"], work, TEST_LIMIT)
    if code != 0:
        print(f"FAIL tests do not pass after restoring the scratch copy: {first_error(out)}")
        return 1
    print("control: restored copy passes again")

    total = (6 + len(C_MUTANTS) + len(FILE_MUTANTS) + len(SPEC_MUTANTS) + len(FILE_SPEC_MUTANTS)
             + len(C_PROOF_MUTANTS) + len(FILE_PROOF_MUTANTS))
    print(f"{total - len(survived)} of {total} caught")
    if survived:
        print("FAIL survived:\n  " + "\n  ".join(survived))
        return 1
    print("PASS mutation")
    return 0


if __name__ == "__main__":
    sys.exit(main())
