/* Written in the plain subset of C that VST can reason about: no side effects
   inside expressions, and each memory access in a statement of its own. */
#include "nf_vm.h"

static void nf_goto(const nf_prog *p, nf_state *s, uint64_t target)
{
    if (target < p->code_len) {
        s->pc = target;
    } else {
        s->status = NF_TRAP_BAD_PC;
    }
}

static uint64_t nf_sext32(uint32_t imm)
{
    uint64_t v = imm;
    if (imm >= 0x80000000u) {
        v = v + 0xFFFFFFFF00000000ULL;
    }
    return v;
}

/* Same test as in_bounds in Step.v, written so that it cannot overflow. */
static int nf_in_bounds(const nf_prog *p, uint64_t ea, uint64_t n)
{
    if (p->mem_size < n) {
        return 0;
    }
    if (ea > p->mem_size - n) {
        return 0;
    }
    return 1;
}

static uint64_t nf_load(const nf_prog *p, uint64_t ea, uint64_t n)
{
    uint64_t v = 0;
    uint64_t i = n;
    while (i > 0) {
        uint8_t b;
        i = i - 1;
        b = p->mem[ea + i];
        v = (v << 8) | (uint64_t)b;
    }
    return v;
}

static void nf_store(const nf_prog *p, uint64_t ea, uint64_t n, uint64_t v)
{
    uint64_t i = 0;
    while (i < n) {
        p->mem[ea + i] = (uint8_t)(v >> (8 * i));
        i = i + 1;
    }
}

static int nf_is_reg(uint8_t r)
{
    return r < NF_NUM_REGS;
}

/* Returns 1 when the fields are a canonical encoding, as decode in Machine.v. */
static int nf_canonical(uint8_t op, uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    switch (op) {
    case 1: /* halt */
    case 51: /* jr */
        return nf_is_reg(a) && b == 0 && c == 0 && imm == 0;
    case 2: /* li */
    case 49: /* bnz */
    case 50: /* jal */
        return nf_is_reg(a) && b == 0 && c == 0;
    case 3: /* mov */
        return nf_is_reg(a) && nf_is_reg(b) && c == 0 && imm == 0;
    case 16: case 17: case 18: case 19: case 20:
    case 21: case 22: case 23: case 24: case 25: /* alu */
    case 26: case 27: /* divu, remu */
        return nf_is_reg(a) && nf_is_reg(b) && nf_is_reg(c) && imm == 0;
    case 32: case 33: case 34: case 35: /* load, store */
        return nf_is_reg(a) && nf_is_reg(b) && c == 0;
    case 48: /* jmp */
    case 64: /* host */
        return a == 0 && b == 0 && c == 0;
    default:
        return 0;
    }
}

static uint64_t nf_alu(uint8_t op, uint64_t x, uint64_t y)
{
    switch (op) {
    case 16: return x + y;
    case 17: return x - y;
    case 18: return x * y;
    case 19: return x & y;
    case 20: return x | y;
    case 21: return x ^ y;
    case 22: return x << (y & 63);
    case 23: return x >> (y & 63);
    case 24:
        if (x < y) { return 1; }
        return 0;
    default: /* 25, the only other value nf_canonical lets through */
        if (x == y) { return 1; }
        return 0;
    }
}

void nf_step(const nf_prog *p, nf_state *s)
{
    uint64_t next;
    uint64_t base;
    uint64_t width;
    uint64_t ea;
    const uint8_t *ins;
    uint8_t op;
    uint8_t a;
    uint8_t b;
    uint8_t c;
    uint32_t imm;

    if (s->status != NF_RUNNING) {
        return;
    }
    if (s->fuel == 0) {
        s->status = NF_OUT_OF_FUEL;
        return;
    }
    s->fuel = s->fuel - 1;
    if (s->pc >= p->code_len) {
        s->status = NF_TRAP_BAD_PC;
        return;
    }

    ins = p->code + s->pc * NF_INSTR_BYTES;
    op = ins[0];
    a = ins[1];
    b = ins[2];
    c = ins[3];
    imm = (uint32_t)ins[4];
    imm = imm | ((uint32_t)ins[5] << 8);
    imm = imm | ((uint32_t)ins[6] << 16);
    imm = imm | ((uint32_t)ins[7] << 24);

    if (!nf_canonical(op, a, b, c, imm)) {
        s->status = NF_TRAP_ILLEGAL;
        return;
    }

    next = s->pc + 1;
    switch (op) {
    case 1: /* halt */
        s->halt_code = s->regs[a];
        s->status = NF_HALTED;
        return;
    case 2: /* li */
        s->regs[a] = nf_sext32(imm);
        nf_goto(p, s, next);
        return;
    case 3: /* mov */
        s->regs[a] = s->regs[b];
        nf_goto(p, s, next);
        return;
    case 26: /* divu */
    case 27: /* remu */
        if (s->regs[c] == 0) {
            s->status = NF_TRAP_DIV_ZERO;
            return;
        }
        if (op == 26) {
            s->regs[a] = s->regs[b] / s->regs[c];
        } else {
            s->regs[a] = s->regs[b] % s->regs[c];
        }
        nf_goto(p, s, next);
        return;
    case 32: /* load8 */
    case 33: /* load64 */
    case 34: /* store8 */
    case 35: /* store64 */
        base = s->regs[b];
        ea = base + nf_sext32(imm);
        width = 1;
        if (op == 33 || op == 35) {
            width = 8;
        }
        if (!nf_in_bounds(p, ea, width)) {
            s->status = NF_TRAP_MEM_FAULT;
            return;
        }
        if (op == 32 || op == 33) {
            s->regs[a] = nf_load(p, ea, width);
        } else {
            nf_store(p, ea, width, s->regs[a]);
        }
        nf_goto(p, s, next);
        return;
    case 48: /* jmp */
        nf_goto(p, s, (uint64_t)imm);
        return;
    case 49: /* bnz */
        if (s->regs[a] == 0) {
            nf_goto(p, s, next);
        } else {
            nf_goto(p, s, (uint64_t)imm);
        }
        return;
    case 50: /* jal */
        s->regs[a] = next;
        nf_goto(p, s, (uint64_t)imm);
        return;
    case 51: /* jr */
        nf_goto(p, s, s->regs[a]);
        return;
    case 64: /* host */
        if ((uint64_t)imm >= p->granted_len || p->granted[imm] == 0) {
            s->status = NF_TRAP_BAD_CAP;
            return;
        }
        s->regs[0] = p->host(p->host_ctx, imm, s->regs[1], s->regs[2]);
        nf_goto(p, s, next);
        return;
    default: /* alu, 16 to 25 */
        s->regs[a] = nf_alu(op, s->regs[b], s->regs[c]);
        nf_goto(p, s, next);
        return;
    }
}
