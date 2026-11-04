/* Differential test: random programs, most of them legal but many ending in a trap, with
   random fuel and small memories. Every tier must end in exactly the state nf_step reaches,
   memory and fuel included. Usage: diff TRIALS [SEED] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "bench.h"

#define MAX_CODE 40
#define MAX_MEM 64

static uint64_t rng_state;

static uint64_t rnd(void)
{
    rng_state = rng_state * 6364136223846793005ULL + 1442695040888963407ULL;
    return rng_state >> 33;
}

static uint64_t word_host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1)
{
    (void)ctx;
    return a0 * 3 + a1 + cap;
}

static uint64_t byte_host(void *ctx, uint32_t cap, uint64_t arg, uint8_t *buf,
                          uint64_t in_len, uint64_t out_limit, uint64_t *out_len)
{
    uint64_t i;
    (void)ctx; (void)cap;
    for (i = 0; i < in_len && i < out_limit; i = i + 1) { buf[i] = (uint8_t)(buf[i] + 1); }
    *out_len = i + (arg == 77 ? out_limit + 1 : 0);
    return in_len;
}

static const uint8_t OPS[] = {4, 5, 6, 7, 28, 29, 30, 31, 80, 36, 37, 38, 39, 2, 3, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 48, 49, 50, 51, 64, 65, 1};

static void random_program(uint8_t *code, uint64_t n)
{
    uint64_t i;
    for (i = 0; i < n; i = i + 1) {
        uint8_t *w = code + i * 8;
        uint8_t op = OPS[rnd() % (sizeof(OPS) - (rnd() % 4 == 0 ? 0 : 1))];
        uint8_t a = (uint8_t)(rnd() % 16), b = (uint8_t)(rnd() % 16), c = (uint8_t)(rnd() % 16);
        uint32_t imm = 0;
        if (op == 2) { imm = (uint32_t)(rnd() % 8) - 2u; b = 0; c = 0; }
        else if (op >= 3 && op <= 7) { c = 0; }
        else if (op >= 32 && op <= 39) { imm = (uint32_t)(rnd() % 80) - 8u; c = 0; }
        else if (op >= 48 && op <= 50) { imm = (uint32_t)(rnd() % (n + 2)); b = 0; c = 0; if (op == 48) { a = 0; } }
        else if (op == 51 || op == 1) { b = 0; c = 0; }
        else if (op == 64 || op == 65) { imm = (uint32_t)(rnd() % 3); a = 0; b = 0; c = 0; }
        /* Now and then, an encoding that must be refused. */
        if (rnd() % 40 == 0) { w[rnd() % 8 == 0 ? 0 : 1] = 0; c = (uint8_t)(rnd() % 256); }
        if (rnd() % 60 == 0) { op = (uint8_t)(rnd() % 256); }
        w[0] = op; w[1] = a; w[2] = b; w[3] = c;
        w[4] = (uint8_t)imm; w[5] = (uint8_t)(imm >> 8); w[6] = (uint8_t)(imm >> 16); w[7] = (uint8_t)(imm >> 24);
    }
}

static uint8_t code[MAX_CODE * 8];
static uint8_t mem0[MAX_MEM], mem_ref[MAX_MEM], mem_t[MAX_MEM + 8];
static nf_slot plain[MAX_CODE], fused[MAX_CODE];
static const uint8_t granted[2] = {1, 0};
static uint8_t io_buf[16];

static void show(const char *name, const nf_state *x, const nf_state *y)
{
    fprintf(stderr, "%s: status %u/%u pc %llu/%llu fuel %llu/%llu\n", name, x->status, y->status,
            (unsigned long long)x->pc, (unsigned long long)y->pc,
            (unsigned long long)x->fuel, (unsigned long long)y->fuel);
}

int main(int argc, char **argv)
{
    static uint64_t counts[16];
    uint64_t trials = argc > 1 ? strtoull(argv[1], NULL, 10) : 100000;
    uint64_t t;
    rng_state = argc > 2 ? strtoull(argv[2], NULL, 10) : 1;
    for (t = 0; t < trials; t = t + 1) {
        /* Static: CompCert's Apple Silicon defect, see tests/stack_audit.py. */
        static nf_prog p;
        static nf_state start, ref, s;
        uint64_t k, i;
        uint64_t n = 1 + rnd() % MAX_CODE;
        uint64_t ms = rnd() % 5 == 0 ? rnd() % 9 : rnd() % MAX_MEM;
        random_program(code, n);
        for (i = 0; i < MAX_MEM; i = i + 1) { mem0[i] = (uint8_t)rnd(); }
        memset(&p, 0, sizeof(p));
        p.code = code; p.code_len = n; p.mem_size = ms;
        p.granted = granted; p.granted_len = 2;
        p.host = word_host; p.host_io = byte_host; p.io_buf = io_buf; p.io_cap = 16;
        memset(&start, 0, sizeof(start));
        for (i = 0; i < 16; i = i + 1) {
            start.regs[i] = rnd() % 4 == 0 ? (rnd() << 33) ^ rnd() : rnd() % (n + 4);
        }
        if (rnd() % 4 == 0) { start.regs[5] = 77; }
        start.pc = rnd() % 16 == 0 ? n + rnd() % 3 : rnd() % n;
        start.fuel = rnd() % 4 == 0 ? rnd() % 6 : rnd() % 400;

        memcpy(mem_ref, mem0, MAX_MEM);
        p.mem = mem_ref;
        nf_predecode(&p, plain, 0);
        nf_predecode(&p, fused, 1);
        ref = start;
        while (ref.status == NF_RUNNING) { nf_step(&p, &ref); }
        counts[ref.status & 15] = counts[ref.status & 15] + 1;

        for (k = 0; k < nf_tier_count; k = k + 1) {
            const nf_tier *ti = &nf_tiers[k];
            if (ti->name[0] == '-') { continue; }
            memcpy(mem_t, mem0, MAX_MEM);
            p.mem = mem_t;
            s = start;
            ti->run(&p, &s, ti->fuse ? fused : plain);
            if (memcmp(&s.regs, &ref.regs, sizeof(s.regs)) != 0 || s.pc != ref.pc || s.fuel != ref.fuel
                || s.status != ref.status || s.halt_code != ref.halt_code
                || memcmp(mem_t, mem_ref, ms) != 0) {
                fprintf(stderr, "trial %llu tier %s differs\n", (unsigned long long)t, ti->name);
                show(ti->name, &s, &ref);
                return 1;
            }
        }
    }
    printf("PASS diff: %llu programs, every tier exact; endings:", (unsigned long long)trials);
    for (t = 0; t < 16; t = t + 1) {
        if (counts[t] != 0) { printf(" %llu=%llu", (unsigned long long)t, (unsigned long long)counts[t]); }
    }
    printf("\n");
    return 0;
}
