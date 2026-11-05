/* Runs a .nfb and counts what executes: each opcode, and the pairs a new instruction would
   replace. Usage: count FILE.nfb */
#include <stdio.h>
#include <stdlib.h>
#include "nf_vm.h"

static uint64_t le64(const uint8_t *p) { uint64_t v = 0; int i; for (i = 7; i >= 0; i = i - 1) { v = v * 256 + p[i]; } return v; }
static uint64_t no_host(void *c, uint32_t k, uint64_t a, uint64_t b) { (void)c; (void)k; (void)a; (void)b; return 0; }
static uint64_t no_io(void *c, uint32_t k, uint64_t a, uint8_t *b, uint64_t i, uint64_t l, uint64_t *o) { (void)c; (void)k; (void)a; (void)b; (void)i; (void)l; *o = 0; return 0; }

int main(int argc, char **argv)
{
    static uint8_t file[1 << 22];
    static uint64_t ops[256];
    static uint8_t granted[8] = {1, 1, 1, 1, 1, 1, 1, 1};
    static uint8_t io[1 << 20];
    FILE *f = fopen(argv[1], "rb");
    size_t n;
    nf_prog p;
    nf_state s;
    uint64_t caps, total = 0, li_use = 0, cmp_branch = 0, add_mem = 0, base;
    int prev = 0, prev_a = 0, i;
    (void)argc;
    n = fread(file, 1, sizeof file, f);
    (void)n;
    caps = le64(file + 32);
    p.code_len = le64(file + 8);
    p.mem_size = le64(file + 16);
    p.code = file + 56 + 4 * caps;
    p.mem = calloc(p.mem_size + 1, 1);
    p.granted = granted;
    p.granted_len = 8;
    p.host = no_host;
    p.host_ctx = NULL;
    p.host_io = no_io;
    p.io_buf = io;
    p.io_cap = le64(file + 24);
    p.modules = le64(file + 48);
    base = 56 + 4 * caps + p.code_len * 8;
    for (i = 0; (uint64_t)i < le64(file + 40); i = i + 1) { p.mem[i] = file[base + (uint64_t)i]; }
    for (i = 0; i < NF_NUM_REGS; i = i + 1) { s.regs[i] = 0; }
    s.pc = 0;
    s.fuel = 1ULL << 40;
    s.halt_code = 0;
    s.status = NF_RUNNING;
    while (s.status == NF_RUNNING) {
        const uint8_t *in = p.code + s.pc * 8;
        int op = in[0], a = in[1], b = in[2], c = in[3];
        ops[op] = ops[op] + 1;
        total = total + 1;
        if (prev == 2 && ((op >= 16 && op <= 31) || op == 80) && (c == prev_a || b == prev_a)) { li_use = li_use + 1; }
        if ((prev == 24 || prev == 25 || prev == 28) && op == 49 && a == prev_a) { cmp_branch = cmp_branch + 1; }
        if (prev == 16 && (op >= 32 && op <= 39) && b == prev_a) { add_mem = add_mem + 1; }
        prev = op;
        prev_a = a;
        nf_step(&p, &s);
    }
    printf("%s status=%u halt=%llu total=%llu li_then_use=%llu compare_then_bnz=%llu add_then_mem=%llu\n  ", argv[1], (unsigned)s.status,
           (unsigned long long)s.halt_code, (unsigned long long)total, (unsigned long long)li_use, (unsigned long long)cmp_branch, (unsigned long long)add_mem);
    for (i = 0; i < 256; i = i + 1) { if (ops[i] != 0) { printf(" %d:%llu", i, (unsigned long long)ops[i]); } }
    printf("\n");
    return 0;
}
