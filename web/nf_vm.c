/* nanoFahr's VM in C: see nf_vm.h. Written in the plain subset of C that VST could reason about, when it was proved: no side
   effects inside expressions, and each memory access in a statement of its own. */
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

/* Same test as the machine's bounds check, written so that it cannot overflow. */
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

/* sel: reg a, reg b, reg c, and the else register in imm */
static int nf_shape_abcd(uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    if (!nf_is_reg(a)) { return 0; }
    if (!nf_is_reg(b)) { return 0; }
    if (!nf_is_reg(c)) { return 0; }
    return imm < 16u;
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
    case 4: case 5: case 6: case 7: /* extension */
        return nf_shape_ab(a, b, c, imm);
    case 16: case 17: case 18: case 19: case 20:
    case 21: case 22: case 23: case 24: case 25:
    case 28: case 29: case 80: case 81: case 82: case 83: /* alu */
    case 26: case 27: case 30: case 31: /* division */
        return nf_shape_abc(a, b, c, imm);
    case 32: case 33: case 34: case 35:
    case 36: case 37: case 38: case 39: /* load, store */
        return nf_shape_ab_imm(a, b, c);
    case 40: /* sel */
        return nf_shape_abcd(a, b, c, imm);
    case 48: /* jmp */
    case 64: /* host */
    case 65: /* hostio */
        return nf_shape_imm(a, b, c);
    case 96: case 97: case 98: case 99: /* float arithmetic */
    case 100: case 101: case 102: /* float comparison */
        return nf_shape_abc(a, b, c, imm);
    case 104: case 105: case 106: case 107: case 108: /* fsqrt, conversions */
        return nf_shape_ab(a, b, c, imm);
    default:
        return 0;
    }
}

/* The high half of a 64 by 64 product, from 32 by 32 parts: C here has no 128-bit type. */
static uint64_t nf_mulhu(uint64_t x, uint64_t y)
{
    uint64_t x0 = x & 0xFFFFFFFFULL;
    uint64_t x1 = x >> 32;
    uint64_t y0 = y & 0xFFFFFFFFULL;
    uint64_t y1 = y >> 32;
    uint64_t p00 = x0 * y0;
    uint64_t p01 = x0 * y1;
    uint64_t p10 = x1 * y0;
    uint64_t p11 = x1 * y1;
    uint64_t mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    return p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
}

/* Checked arithmetic. 0x8000000000000000, -2^63, is Undefined: it spreads, and a result outside the
   symmetric range gives it. A result of exactly -2^63 is returned as it is, which is the same word. */

/* 1 when the signed sum overflows: both inputs have the same sign, and the wrapped sum the other. */
static uint64_t nf_ovadd(uint64_t x, uint64_t y)
{
    uint64_t r = x + y;
    return ((x ^ r) & (y ^ r)) >> 63;
}

/* 1 when the signed difference overflows: the inputs have different signs, and the wrapped
   difference has not kept the sign of x. */
static uint64_t nf_ovsub(uint64_t x, uint64_t y)
{
    uint64_t r = x - y;
    return ((x ^ y) & (x ^ r)) >> 63;
}

/* The high half of the signed product: the unsigned one, less the other operand for each negative one. */
static uint64_t nf_mulhs(uint64_t x, uint64_t y)
{
    int64_t sx = (int64_t)x;
    int64_t sy = (int64_t)y;
    uint64_t hx = (uint64_t)(sx >> 63) & y;
    uint64_t hy = (uint64_t)(sy >> 63) & x;
    uint64_t hi = nf_mulhu(x, y);
    return hi - hx - hy;
}

static uint64_t nf_cadd(uint64_t x, uint64_t y)
{
    uint64_t over;
    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }
    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }
    over = nf_ovadd(x, y);
    if (over != 0) { return 0x8000000000000000ULL; }
    return x + y;
}

static uint64_t nf_csub(uint64_t x, uint64_t y)
{
    uint64_t over;
    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }
    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }
    over = nf_ovsub(x, y);
    if (over != 0) { return 0x8000000000000000ULL; }
    return x - y;
}

/* The product fits exactly when its high half is the sign of its low half. */
static uint64_t nf_cmul(uint64_t x, uint64_t y)
{
    uint64_t lo = x * y;
    int64_t slo = (int64_t)lo;
    uint64_t sign = (uint64_t)(slo >> 63);
    uint64_t hi;
    if (x == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }
    if (y == 0x8000000000000000ULL) { return 0x8000000000000000ULL; }
    hi = nf_mulhs(x, y);
    if (hi != sign) { return 0x8000000000000000ULL; }
    return lo;
}

static uint64_t nf_ext(uint8_t op, uint64_t x)
{
    uint64_t v;
    switch (op) {
    case 4:
        v = x & 0xFFULL;
        if (v >= 0x80ULL) { return v - 0x100ULL; }
        return v;
    case 5:
        v = x & 0xFFFFULL;
        if (v >= 0x8000ULL) { return v - 0x10000ULL; }
        return v;
    case 6:
        v = x & 0xFFFFFFFFULL;
        if (v >= 0x80000000ULL) { return v - 0x100000000ULL; }
        return v;
    default: /* 7 */
        return x & 0xFFFFFFFFULL;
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
    case 25:
        if (x == y) { return 1; }
        return 0;
    case 28:
        if ((int64_t)x < (int64_t)y) { return 1; }
        return 0;
    case 29:
        return (uint64_t)((int64_t)x >> (y & 63));
    case 80:
        return nf_mulhu(x, y);
    case 81:
        return nf_cadd(x, y);
    case 82:
        return nf_csub(x, y);
    default: /* 83, the only other value nf_canonical lets through */
        return nf_cmul(x, y);
    }
}

/* Called with y not zero. C leaves the most negative word divided by -1 undefined, so -1
   does not reach the signed division. */
static uint64_t nf_div_eval(uint8_t op, uint64_t x, uint64_t y)
{
    int64_t sx = (int64_t)x;
    int64_t sy = (int64_t)y;
    switch (op) {
    case 26:
        return x / y;
    case 27:
        return x % y;
    case 30:
        if (y == 0xFFFFFFFFFFFFFFFFULL) { return (uint64_t)0 - x; }
        return (uint64_t)(sx / sy);
    default: /* 31 */
        if (y == 0xFFFFFFFFFFFFFFFFULL) { return 0; }
        return (uint64_t)(sx % sy);
    }
}

/* Floats, as the 64 bits of their IEEE encoding. Hardware disagrees about NaN payloads, and
   `v != v` does not reliably detect a NaN under every compiler, so this reads the bits. */
union nf_f64 { uint64_t u; double d; };
union nf_f32 { uint32_t u; float f; };

static uint64_t nf_canon64(uint64_t r)
{
    if ((r & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) {
        return 0x7FF8000000000000ULL;
    }
    return r;
}

static uint32_t nf_canon32(uint32_t r)
{
    if ((r & 0x7FFFFFFFu) > 0x7F800000u) {
        return 0x7FC00000u;
    }
    return r;
}

static uint64_t nf_fadd(uint64_t x, uint64_t y)
{
    union nf_f64 b;
    double dx;
    double dy;
    double v;
    uint64_t r;
    b.u = x;
    dx = b.d;
    b.u = y;
    dy = b.d;
    v = dx + dy;
    b.d = v;
    r = b.u;
    return nf_canon64(r);
}

static uint64_t nf_fsub(uint64_t x, uint64_t y)
{
    union nf_f64 b;
    double dx;
    double dy;
    double v;
    uint64_t r;
    b.u = x;
    dx = b.d;
    b.u = y;
    dy = b.d;
    v = dx - dy;
    b.d = v;
    r = b.u;
    return nf_canon64(r);
}

static uint64_t nf_fmul(uint64_t x, uint64_t y)
{
    union nf_f64 b;
    double dx;
    double dy;
    double v;
    uint64_t r;
    b.u = x;
    dx = b.d;
    b.u = y;
    dy = b.d;
    v = dx * dy;
    b.d = v;
    r = b.u;
    return nf_canon64(r);
}

static uint64_t nf_fdiv(uint64_t x, uint64_t y)
{
    union nf_f64 b;
    double dx;
    double dy;
    double v;
    uint64_t r;
    b.u = x;
    dx = b.d;
    b.u = y;
    dy = b.d;
    v = dx / dy;
    b.d = v;
    r = b.u;
    return nf_canon64(r);
}

static uint64_t nf_fbin(uint8_t op, uint64_t x, uint64_t y)
{
    switch (op) {
    case 96: return nf_fadd(x, y);
    case 97: return nf_fsub(x, y);
    case 98: return nf_fmul(x, y);
    default: /* 99 */
        return nf_fdiv(x, y);
    }
}

static int nf_is_nan(uint64_t x)
{
    return (x & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL;
}

/* Orders floats as numbers, with both zeros at 0. Compared as signed. */
static uint64_t nf_fkey(uint64_t x)
{
    uint64_t m = x & 0x7FFFFFFFFFFFFFFFULL;
    if (x >= 0x8000000000000000ULL) {
        return (uint64_t)0 - m;
    }
    return m;
}

static uint64_t nf_fcmp(uint8_t op, uint64_t x, uint64_t y)
{
    int nan = nf_is_nan(x);
    uint64_t kx;
    uint64_t ky;
    if (nan) { return 0; }
    nan = nf_is_nan(y);
    if (nan) { return 0; }
    kx = nf_fkey(x);
    ky = nf_fkey(y);
    switch (op) {
    case 100:
        if ((int64_t)kx < (int64_t)ky) { return 1; }
        return 0;
    case 101:
        if ((int64_t)kx <= (int64_t)ky) { return 1; }
        return 0;
    default: /* 102 */
        if (kx == ky) { return 1; }
        return 0;
    }
}

/* Integer operations on the bits, because a C cast is not portable here: it truncates. A NaN
   gives 0, and anything out of range the nearest representable value. */
static uint64_t nf_signed_as(uint64_t x, uint64_t v)
{
    if (x < 0x8000000000000000ULL) {
        return v;
    }
    return (uint64_t)0 - v;
}

static uint64_t nf_ftoi(uint64_t x)
{
    uint64_t e = (x >> 52) & 2047ULL;
    uint64_t fr = x & 0xFFFFFFFFFFFFFULL;
    uint64_t m = fr + 0x10000000000000ULL;
    int nan = nf_is_nan(x);
    if (nan) {
        return 0;
    }
    if (e < 1023ULL) {
        return 0;
    }
    if (e >= 1086ULL) {
        if (x < 0x8000000000000000ULL) { return 0x7FFFFFFFFFFFFFFFULL; }
        return 0x8000000000000000ULL;
    }
    if (e < 1075ULL) {
        return nf_signed_as(x, m >> (1075ULL - e));
    }
    return nf_signed_as(x, m << (e - 1075ULL));
}

/* From the two halves, because VST cannot reason about a cast from 64 bits to double. The
   multiply is exact, so the only rounding is in the add, and this is the rounded 64-bit value:
   of_long_decomp in CompCert's Floats.v. */
static uint64_t nf_itof(uint64_t x)
{
    union nf_f64 b;
    int32_t hi = (int32_t)(x >> 32);
    uint32_t lo = (uint32_t)x;
    double dh = (double)hi;
    double dl = (double)lo;
    double v = dh * 4294967296.0 + dl;
    uint64_t r;
    b.d = v;
    r = b.u;
    return nf_canon64(r);
}

/* An f32 is the low 32 bits of a register. The top half is ignored on input and zero on output. */
static uint64_t nf_ftos(uint64_t x)
{
    union nf_f64 b;
    union nf_f32 g;
    double d;
    float v;
    uint32_t r;
    b.u = x;
    d = b.d;
    v = (float)d;
    g.f = v;
    r = g.u;
    r = nf_canon32(r);
    return (uint64_t)r;
}

static uint64_t nf_stof(uint64_t x)
{
    union nf_f64 b;
    union nf_f32 g;
    uint32_t lo = (uint32_t)x;
    float f;
    double v;
    uint64_t r;
    g.u = lo;
    f = g.f;
    v = (double)f;
    b.d = v;
    r = b.u;
    return nf_canon64(r);
}

/* In nf_sqrt.c, which says why. */
extern double nf_sqrt_raw(double x);

static uint64_t nf_fsqrt(uint64_t x)
{
    union nf_f64 b;
    double d;
    double v;
    uint64_t r;
    b.u = x;
    d = b.d;
    v = nf_sqrt_raw(d);
    b.d = v;
    r = b.u;
    return nf_canon64(r);
}

static uint64_t nf_fun1(uint8_t op, uint64_t x)
{
    switch (op) {
    case 104: return nf_fsqrt(x);
    case 105: return nf_itof(x);
    case 106: return nf_ftoi(x);
    case 107: return nf_ftos(x);
    default: /* 108 */
        return nf_stof(x);
    }
}

/* Whether this program has the module an opcode belongs to: module_on in Machine.v. */
static int nf_module_on(const nf_prog *p, uint8_t op)
{
    uint64_t on;
    if (op < 96) {
        return 1;
    }
    on = p->modules;
    return (on & NF_MODULE_F64) != 0;
}

/* What an opcode costs in fuel: opcode_cost in Machine.v. */
static uint64_t nf_cost(uint8_t op)
{
    (void)op;
    return 1;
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

/* rA := rC if rB is not zero, else the register the immediate names. */
static void nf_exec_sel(const nf_prog *p, nf_state *s, uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    uint64_t next = s->pc + 1;
    uint64_t v = s->regs[imm];
    if (s->regs[b] != 0) {
        v = s->regs[c];
    }
    s->regs[a] = v;
    nf_goto(p, s, next);
}

static void nf_exec_ext(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b)
{
    uint64_t next = s->pc + 1;
    uint64_t x = s->regs[b];
    uint64_t r = nf_ext(op, x);
    s->regs[a] = r;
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
    uint64_t r;
    if (y == 0) {
        s->status = NF_TRAP_DIV_ZERO;
        return;
    }
    r = nf_div_eval(op, x, y);
    s->regs[a] = r;
    nf_goto(p, s, next);
}

static void nf_exec_fbin(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b, uint8_t c)
{
    uint64_t next = s->pc + 1;
    uint64_t x = s->regs[b];
    uint64_t y = s->regs[c];
    uint64_t r = nf_fbin(op, x, y);
    s->regs[a] = r;
    nf_goto(p, s, next);
}

static void nf_exec_fcmp(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b, uint8_t c)
{
    uint64_t next = s->pc + 1;
    uint64_t x = s->regs[b];
    uint64_t y = s->regs[c];
    uint64_t r = nf_fcmp(op, x, y);
    s->regs[a] = r;
    nf_goto(p, s, next);
}

static void nf_exec_fun1(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b)
{
    uint64_t next = s->pc + 1;
    uint64_t x = s->regs[b];
    uint64_t r = nf_fun1(op, x);
    s->regs[a] = r;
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

/* Dispatch is split by opcode range. VST's proof of one switch over every opcode does not
   fit in memory, and this keeps each switch to the few labels it needs. */

static void nf_exec_low(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b, uint32_t imm)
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
    default: /* extension, 4 to 7 */
        nf_exec_ext(p, s, op, a, b);
        return;
    }
}

static void nf_exec_arith(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b, uint8_t c)
{
    switch (op) {
    case 26: /* divu */
    case 27: /* remu */
    case 30: /* divs */
    case 31: /* rems */
        nf_exec_div(p, s, op, a, b, c);
        return;
    default: /* alu, 16 to 25, 28, 29 */
        nf_exec_alu(p, s, op, a, b, c);
        return;
    }
}

static void nf_exec_mem(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b, uint32_t imm)
{
    switch (op) {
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
    case 36: /* load16 */
        nf_exec_load(p, s, a, b, imm, 2);
        return;
    case 37: /* load32 */
        nf_exec_load(p, s, a, b, imm, 4);
        return;
    case 38: /* store16 */
        nf_exec_store(p, s, a, b, imm, 2);
        return;
    default: /* store32, 39 */
        nf_exec_store(p, s, a, b, imm, 4);
        return;
    }
}

static void nf_exec_flow(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    switch (op) {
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
    default: /* alu, 80 */
        nf_exec_alu(p, s, op, a, b, c);
        return;
    }
}

static void nf_exec_float(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b, uint8_t c)
{
    if (op < 100) {
        nf_exec_fbin(p, s, op, a, b, c);
    } else if (op < 104) {
        nf_exec_fcmp(p, s, op, a, b, c);
    } else {
        nf_exec_fun1(p, s, op, a, b);
    }
}

static void nf_execute(const nf_prog *p, nf_state *s, uint8_t op, uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    if (op < 16) {
        nf_exec_low(p, s, op, a, b, imm);
    } else if (op < 32) {
        nf_exec_arith(p, s, op, a, b, c);
    } else if (op == 40) {
        nf_exec_sel(p, s, a, b, c, imm);
    } else if (op < 48) {
        nf_exec_mem(p, s, op, a, b, imm);
    } else if (op < 96) {
        nf_exec_flow(p, s, op, a, b, c, imm);
    } else {
        nf_exec_float(p, s, op, a, b, c);
    }
}

void nf_step(const nf_prog *p, nf_state *s)
{
    uint32_t status = s->status;
    uint64_t fuel;
    uint64_t pc;
    uint64_t code_len;
    uint64_t price;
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
    pc = s->pc;
    code_len = p->code_len;
    if (pc >= code_len) {
        s->fuel = fuel - 1;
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

    ok = nf_module_on(p, op);
    if (!ok) {
        s->fuel = fuel - 1;
        s->status = NF_TRAP_ILLEGAL;
        return;
    }
    ok = nf_canonical(op, a, b, c, imm);
    if (!ok) {
        s->fuel = fuel - 1;
        s->status = NF_TRAP_ILLEGAL;
        return;
    }
    /* With too little fuel the instruction does not run, and nothing else changes. */
    price = nf_cost(op);
    if (fuel < price) {
        s->status = NF_OUT_OF_FUEL;
        return;
    }
    s->fuel = fuel - price;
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
