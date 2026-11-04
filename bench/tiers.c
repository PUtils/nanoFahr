/* The interpreter speedups, one tier per change, so each is priced on its own. This is an
   experiment and carries no proofs: docs/design/speed.md says what would have to be proved. */
#include "bench.h"

static int reg_ok(uint8_t r)
{
    return r < NF_NUM_REGS;
}

/* What op becomes, or NF_S_SLOW. Illegal encodings, host calls, halt, memory operations a
   too-small memory could never satisfy, jumps outside the code and falling off the end all
   stay slow, so nf_step alone decides what they do. */
static uint8_t classify(const nf_prog *p, uint64_t pc, uint8_t op, uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    int last = pc + 1 >= p->code_len;
    switch (op) {
    case 2:
        if (last || !reg_ok(a) || b != 0 || c != 0) { return NF_S_SLOW; }
        return NF_S_LI;
    case 3:
        if (last || !reg_ok(a) || !reg_ok(b) || c != 0 || imm != 0) { return NF_S_SLOW; }
        return NF_S_MOV;
    case 16: case 17: case 18: case 19: case 20: case 21: case 22: case 23: case 24: case 25: case 26: case 27:
        if (last || !reg_ok(a) || !reg_ok(b) || !reg_ok(c) || imm != 0) { return NF_S_SLOW; }
        return (uint8_t)(NF_S_ADD + (op - 16));
    case 32:
        if (last || !reg_ok(a) || !reg_ok(b) || c != 0 || p->mem_size < 1) { return NF_S_SLOW; }
        return NF_S_LOAD8;
    case 33:
        if (last || !reg_ok(a) || !reg_ok(b) || c != 0 || p->mem_size < 8) { return NF_S_SLOW; }
        return NF_S_LOAD64;
    case 34:
        if (last || !reg_ok(a) || !reg_ok(b) || c != 0 || p->mem_size < 1) { return NF_S_SLOW; }
        return NF_S_STORE8;
    case 35:
        if (last || !reg_ok(a) || !reg_ok(b) || c != 0 || p->mem_size < 8) { return NF_S_SLOW; }
        return NF_S_STORE64;
    case 48:
        if (a != 0 || b != 0 || c != 0 || (uint64_t)imm >= p->code_len) { return NF_S_SLOW; }
        return NF_S_JMP;
    case 49:
        if (last || !reg_ok(a) || b != 0 || c != 0 || (uint64_t)imm >= p->code_len) { return NF_S_SLOW; }
        return NF_S_BNZ;
    case 50:
        if (last || !reg_ok(a) || b != 0 || c != 0 || (uint64_t)imm >= p->code_len) { return NF_S_SLOW; }
        return NF_S_JAL;
    case 51:
        if (!reg_ok(a) || b != 0 || c != 0 || imm != 0) { return NF_S_SLOW; }
        return NF_S_JR;
    default:
        return NF_S_SLOW;
    }
}

void nf_predecode(const nf_prog *p, nf_slot *d, int fuse)
{
    uint64_t pc;
    uint64_t next_rem = 0;
    for (pc = 0; pc < p->code_len; pc = pc + 1) {
        const uint8_t *w = p->code + pc * NF_INSTR_BYTES;
        uint32_t imm = (uint32_t)w[4] + (uint32_t)w[5] * 256u + (uint32_t)w[6] * 65536u + (uint32_t)w[7] * 16777216u;
        d[pc].op = classify(p, pc, w[0], w[1], w[2], w[3], imm);
        d[pc].a = w[1];
        d[pc].b = w[2];
        d[pc].c = w[3];
        d[pc].imm = imm;
        d[pc].pad = 0;
    }
    /* Blocks end after a transfer and before a slow slot, which charges for itself. */
    for (pc = p->code_len; pc > 0; pc = pc - 1) {
        nf_slot *x = &d[pc - 1];
        uint8_t op = x->op;
        if (op == NF_S_SLOW) {
            x->rem = 0;
        } else if (op == NF_S_JMP || op == NF_S_BNZ || op == NF_S_JAL || op == NF_S_JR) {
            x->rem = 1;
        } else {
            x->rem = 1 + (uint32_t)next_rem;
        }
        next_rem = x->rem;
    }
    if (fuse) {
        for (pc = 0; pc + 1 < p->code_len; pc = pc + 1) {
            nf_slot *x = &d[pc];
            const nf_slot *y = &d[pc + 1];
            /* The second slot stays as it is, so a jump to it still works. */
            if ((x->op == NF_S_LTU || x->op == NF_S_EQ) && y->op == NF_S_BNZ && y->a == x->a) {
                x->op = x->op == NF_S_LTU ? NF_S_LTU_BNZ : NF_S_EQ_BNZ;
                x->imm = y->imm;
            } else if (x->op == NF_S_ADD && y->op == NF_S_JMP) {
                x->op = NF_S_ADD_JMP;
                x->imm = y->imm;
            }
        }
    }
}

/* B: prepared code, every other check as nf_step does it. */
#define T_NAME run_prepared
#include "tiers.inc"

/* C: + jump targets and falling off the end settled in advance. */
#define T_NAME run_static
#define T_STATIC
#include "tiers.inc"

/* D: + one comparison per bounds check. */
#define T_NAME run_limit
#define T_STATIC
#define T_LIMIT
#include "tiers.inc"

/* E: + fuel per block. */
#define T_NAME run_blocks
#define T_STATIC
#define T_LIMIT
#define T_BLOCKS
#include "tiers.inc"

/* F: + superinstructions. */
#define T_NAME run_fused
#define T_STATIC
#define T_LIMIT
#define T_BLOCKS
#define T_FUSE
#include "tiers.inc"

/* G: + load64 and store64 as one access. */
#define T_NAME run_wide
#define T_STATIC
#define T_LIMIT
#define T_BLOCKS
#define T_FUSE
#define T_WIDE
#include "tiers.inc"

/* Prices against G: what removing a guarantee would buy. Not candidates. */
#define T_NAME price_nofuel
#define T_STATIC
#define T_LIMIT
#define T_NOFUEL
#define T_FUSE
#define T_WIDE
#include "tiers.inc"

#define T_NAME price_nobounds
#define T_STATIC
#define T_LIMIT
#define T_BLOCKS
#define T_NOBOUNDS
#define T_FUSE
#define T_WIDE
#include "tiers.inc"

#define T_NAME price_neither
#define T_STATIC
#define T_LIMIT
#define T_NOFUEL
#define T_NOBOUNDS
#define T_FUSE
#define T_WIDE
#include "tiers.inc"

/* A: the proved VM as it is, one call per instruction. */
static void run_oneloop(const nf_prog *p, nf_state *s, const nf_slot *d)
{
    (void)d;
    while (s->status == NF_RUNNING) {
        nf_step(p, s);
    }
}

void nf_run_plain(const nf_prog *p, nf_state *s, const nf_slot *d);

const nf_tier nf_tiers[] = {
    {"step", run_oneloop, 0, 0},
    {"prepared", run_prepared, 0, 0},
    {"static", run_static, 0, 0},
    {"limit", run_limit, 0, 0},
    {"blocks", run_blocks, 0, 0},
    {"fused", run_fused, 1, 0},
    {"wide", run_wide, 1, 0},
    {"plain", nf_run_plain, 1, 0},
    {"-fuel", price_nofuel, 1, 0},
    {"-bounds", price_nobounds, 1, 0},
    {"-both", price_neither, 1, 0},
};
const uint64_t nf_tier_count = sizeof(nf_tiers) / sizeof(nf_tiers[0]);
