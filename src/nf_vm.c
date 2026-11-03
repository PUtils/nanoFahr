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
        v = v * 256 + (uint64_t)b;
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

static void nf_copy_in(const nf_prog *p, uint64_t ea, uint64_t n)
{
    uint64_t i = 0;
    while (i < n) {
        uint8_t b = p->mem[ea + i];
        p->io_buf[i] = b;
        i = i + 1;
    }
}

static void nf_copy_out(const nf_prog *p, uint64_t ea, uint64_t n)
{
    uint64_t i = 0;
    while (i < n) {
        uint8_t b = p->io_buf[i];
        p->mem[ea + i] = b;
        i = i + 1;
    }
}

static int nf_is_reg(uint8_t r)
{
    return r < NF_NUM_REGS;
}

static int nf_is_zero(uint32_t x)
{
    return x == 0;
}

/* The encoding shapes. Each returns 1 when the fields it is given fit: registers must
   be in range, and fields the instruction does not use must be zero. */

/* halt, jr: reg a */
static int nf_shape_a(uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    if (!nf_is_reg(a)) { return 0; }
    if (!nf_is_zero(b)) { return 0; }
    if (!nf_is_zero(c)) { return 0; }
    return nf_is_zero(imm);
}

/* li, bnz, jal: reg a, imm */
static int nf_shape_a_imm(uint8_t a, uint8_t b, uint8_t c)
{
    if (!nf_is_reg(a)) { return 0; }
    if (!nf_is_zero(b)) { return 0; }
    return nf_is_zero(c);
}

/* mov: reg a, reg b */
static int nf_shape_ab(uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    if (!nf_is_reg(a)) { return 0; }
    if (!nf_is_reg(b)) { return 0; }
    if (!nf_is_zero(c)) { return 0; }
    return nf_is_zero(imm);
}

/* alu, divu, remu: reg a, reg b, reg c */
static int nf_shape_abc(uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    if (!nf_is_reg(a)) { return 0; }
    if (!nf_is_reg(b)) { return 0; }
    if (!nf_is_reg(c)) { return 0; }
    return nf_is_zero(imm);
}

/* load, store: reg a, reg b, imm */
static int nf_shape_ab_imm(uint8_t a, uint8_t b, uint8_t c)
{
    if (!nf_is_reg(a)) { return 0; }
    if (!nf_is_reg(b)) { return 0; }
    return nf_is_zero(c);
}

/* jmp, host: imm */
static int nf_shape_imm(uint8_t a, uint8_t b, uint8_t c)
{
    if (!nf_is_zero(a)) { return 0; }
    if (!nf_is_zero(b)) { return 0; }
    return nf_is_zero(c);
}

/* Returns 1 when the fields are a canonical encoding, as decode in Machine.v. */
static int nf_canonical(uint8_t op, uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    switch (op) {
    case 1: /* halt */
    case 51: /* jr */
        return nf_shape_a(a, b, c, imm);
    case 2: /* li */
    case 49: /* bnz */
    case 50: /* jal */
        return nf_shape_a_imm(a, b, c);
    case 3: /* mov */
        return nf_shape_ab(a, b, c, imm);
    case 16: case 17: case 18: case 19: case 20:
    case 21: case 22: case 23: case 24: case 25: /* alu */
    case 26: case 27: /* divu, remu */
        return nf_shape_abc(a, b, c, imm);
    case 32: case 33: case 34: case 35: /* load, store */
        return nf_shape_ab_imm(a, b, c);
    case 48: /* jmp */
    case 64: /* host */
    case 65: /* hostio */
        return nf_shape_imm(a, b, c);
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

/* One function per family of instructions, so each can be proved on its own. Each
   is called only with a canonical encoding and with the fuel already charged. */

static void nf_exec_halt(nf_state *s, uint8_t a)
{
    s->halt_code = s->regs[a];
    s->status = NF_HALTED;
}

static void nf_exec_li(const nf_prog *p, nf_state *s, uint8_t a, uint32_t imm)
{
    uint64_t next = s->pc + 1;
    s->regs[a] = nf_sext32(imm);
    nf_goto(p, s, next);
}

static void nf_exec_mov(const nf_prog *p, nf_state *s, uint8_t a, uint8_t b)
{
    uint64_t next = s->pc + 1;
    s->regs[a] = s->regs[b];
    nf_goto(p, s, next);
}

static void nf_exec_alu(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b, uint8_t c)
{
    uint64_t next = s->pc + 1;
    uint64_t x = s->regs[b];
    uint64_t y = s->regs[c];
    uint64_t r = nf_alu(op, x, y);
    s->regs[a] = r;
    nf_goto(p, s, next);
}

static void nf_exec_div(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b, uint8_t c)
{
    uint64_t next = s->pc + 1;
    uint64_t x = s->regs[b];
    uint64_t y = s->regs[c];
    if (y == 0) {
        s->status = NF_TRAP_DIV_ZERO;
        return;
    }
    if (op == 26) {
        s->regs[a] = x / y;
    } else {
        s->regs[a] = x % y;
    }
    nf_goto(p, s, next);
}

static void nf_exec_load(const nf_prog *p, nf_state *s, uint8_t a, uint8_t b, uint32_t imm, uint64_t width)
{
    uint64_t next = s->pc + 1;
    uint64_t base = s->regs[b];
    uint64_t ea = base + nf_sext32(imm);
    uint64_t v;
    if (!nf_in_bounds(p, ea, width)) {
        s->status = NF_TRAP_MEM_FAULT;
        return;
    }
    v = nf_load(p, ea, width);
    s->regs[a] = v;
    nf_goto(p, s, next);
}

static void nf_exec_store(const nf_prog *p, nf_state *s, uint8_t a, uint8_t b, uint32_t imm, uint64_t width)
{
    uint64_t next = s->pc + 1;
    uint64_t base = s->regs[b];
    uint64_t v = s->regs[a];
    uint64_t ea = base + nf_sext32(imm);
    if (!nf_in_bounds(p, ea, width)) {
        s->status = NF_TRAP_MEM_FAULT;
        return;
    }
    nf_store(p, ea, width, v);
    nf_goto(p, s, next);
}

static void nf_exec_bnz(const nf_prog *p, nf_state *s, uint8_t a, uint32_t imm)
{
    uint64_t next = s->pc + 1;
    uint64_t v = s->regs[a];
    if (v == 0) {
        nf_goto(p, s, next);
    } else {
        nf_goto(p, s, (uint64_t)imm);
    }
}

static void nf_exec_jal(const nf_prog *p, nf_state *s, uint8_t a, uint32_t imm)
{
    uint64_t next = s->pc + 1;
    s->regs[a] = next;
    nf_goto(p, s, (uint64_t)imm);
}

static void nf_exec_jr(const nf_prog *p, nf_state *s, uint8_t a)
{
    uint64_t target = s->regs[a];
    nf_goto(p, s, target);
}

static void nf_exec_host(const nf_prog *p, nf_state *s, uint32_t imm)
{
    uint64_t next = s->pc + 1;
    uint64_t glen = p->granted_len;
    const uint8_t *table = p->granted;
    nf_host_fn host;
    void *ctx;
    uint64_t a0 = s->regs[1];
    uint64_t a1 = s->regs[2];
    uint8_t held;
    uint64_t r;
    if ((uint64_t)imm >= glen) {
        s->status = NF_TRAP_BAD_CAP;
        return;
    }
    held = table[imm];
    if (held == 0) {
        s->status = NF_TRAP_BAD_CAP;
        return;
    }
    host = p->host;
    ctx = p->host_ctx;
    r = host(ctx, imm, a0, a1);
    s->regs[0] = r;
    nf_goto(p, s, next);
}

/* Everything that can be refused is refused before the host runs. */
static void nf_exec_hostio(const nf_prog *p, nf_state *s, uint32_t imm)
{
    uint64_t next = s->pc + 1;
    uint64_t glen = p->granted_len;
    const uint8_t *table = p->granted;
    uint64_t in_addr = s->regs[1];
    uint64_t in_len = s->regs[2];
    uint64_t out_addr = s->regs[3];
    uint64_t out_limit = s->regs[4];
    uint64_t arg = s->regs[5];
    uint64_t io_cap = p->io_cap;
    uint8_t held;
    int ok;
    nf_host_io_fn host;
    void *ctx;
    uint8_t *buf;
    uint64_t out_len;
    uint64_t r;
    uint64_t n;
    if ((uint64_t)imm >= glen) {
        s->status = NF_TRAP_BAD_CAP;
        return;
    }
    held = table[imm];
    if (held == 0) {
        s->status = NF_TRAP_BAD_CAP;
        return;
    }
    ok = nf_in_bounds(p, in_addr, in_len);
    if (!ok) {
        s->status = NF_TRAP_MEM_FAULT;
        return;
    }
    ok = nf_in_bounds(p, out_addr, out_limit);
    if (!ok) {
        s->status = NF_TRAP_MEM_FAULT;
        return;
    }
    if (in_len > io_cap) {
        s->status = NF_TRAP_IO_TOO_LARGE;
        return;
    }
    if (out_limit > io_cap) {
        s->status = NF_TRAP_IO_TOO_LARGE;
        return;
    }
    nf_copy_in(p, in_addr, in_len);
    host = p->host_io;
    ctx = p->host_ctx;
    buf = p->io_buf;
    r = host(ctx, imm, arg, buf, in_len, out_limit, &out_len);
    n = out_len;
    if (n > out_limit) {
        s->status = NF_TRAP_HOST_FAULT;
        return;
    }
    nf_copy_out(p, out_addr, n);
    s->regs[0] = r;
    s->regs[1] = n;
    nf_goto(p, s, next);
}

static void nf_execute(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    switch (op) {
    case 1: /* halt */
        nf_exec_halt(s, a);
        return;
    case 2: /* li */
        nf_exec_li(p, s, a, imm);
        return;
    case 3: /* mov */
        nf_exec_mov(p, s, a, b);
        return;
    case 26: /* divu */
    case 27: /* remu */
        nf_exec_div(p, s, op, a, b, c);
        return;
    case 32: /* load8 */
        nf_exec_load(p, s, a, b, imm, 1);
        return;
    case 33: /* load64 */
        nf_exec_load(p, s, a, b, imm, 8);
        return;
    case 34: /* store8 */
        nf_exec_store(p, s, a, b, imm, 1);
        return;
    case 35: /* store64 */
        nf_exec_store(p, s, a, b, imm, 8);
        return;
    case 48: /* jmp */
        nf_goto(p, s, (uint64_t)imm);
        return;
    case 49: /* bnz */
        nf_exec_bnz(p, s, a, imm);
        return;
    case 50: /* jal */
        nf_exec_jal(p, s, a, imm);
        return;
    case 51: /* jr */
        nf_exec_jr(p, s, a);
        return;
    case 64: /* host */
        nf_exec_host(p, s, imm);
        return;
    case 65: /* hostio */
        nf_exec_hostio(p, s, imm);
        return;
    default: /* alu, 16 to 25 */
        nf_exec_alu(p, s, op, a, b, c);
        return;
    }
}

void nf_step(const nf_prog *p, nf_state *s)
{
    uint32_t status = s->status;
    uint64_t fuel;
    uint64_t pc;
    uint64_t code_len;
    const uint8_t *code;
    uint64_t at;
    uint8_t op;
    uint8_t a;
    uint8_t b;
    uint8_t c;
    uint8_t i4;
    uint8_t i5;
    uint8_t i6;
    uint8_t i7;
    uint32_t imm;
    int ok;

    if (status != NF_RUNNING) {
        return;
    }
    fuel = s->fuel;
    if (fuel == 0) {
        s->status = NF_OUT_OF_FUEL;
        return;
    }
    s->fuel = fuel - 1;
    pc = s->pc;
    code_len = p->code_len;
    if (pc >= code_len) {
        s->status = NF_TRAP_BAD_PC;
        return;
    }

    code = p->code;
    at = pc * NF_INSTR_BYTES;
    op = code[at];
    a = code[at + 1];
    b = code[at + 2];
    c = code[at + 3];
    i4 = code[at + 4];
    i5 = code[at + 5];
    i6 = code[at + 6];
    i7 = code[at + 7];
    imm = (uint32_t)i4 + (uint32_t)i5 * 256u + (uint32_t)i6 * 65536u + (uint32_t)i7 * 16777216u;

    ok = nf_canonical(op, a, b, c, imm);
    if (!ok) {
        s->status = NF_TRAP_ILLEGAL;
        return;
    }
    nf_execute(p, s, op, a, b, c, imm);
}

int nf_sys_step(nf_instance *insts, uint64_t count, uint64_t i)
{
    if (i >= count) {
        return 1;
    }
    nf_step(&insts[i].prog, &insts[i].state);
    return 0;
}

int nf_sys_run(nf_instance *insts, uint64_t count, const uint64_t *sched, uint64_t sched_len)
{
    uint64_t k = 0;
    while (k < sched_len) {
        uint64_t i = sched[k];
        int r = nf_sys_step(insts, count, i);
        if (r != 0) {
            return 1;
        }
        k = k + 1;
    }
    return 0;
}
