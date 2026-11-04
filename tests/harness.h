/* Runs one test vector to completion and prints its final state. Shared by the
   command-line runner and the CompCert interpreter build, so both print the same
   line as the reference runner in ref/main.ml. */
#ifndef NF_HARNESS_H
#define NF_HARNESS_H

#include <stdio.h>
#include "nf_vm.h"

/* The test host. ref/main.ml implements the same function. */
static uint64_t test_host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1)
{
    uint64_t *world = (uint64_t *)ctx;
    uint64_t ret = a0 + 3 * a1 + *world + (uint64_t)cap;
    *world = *world + 1;
    return ret;
}

/* mem must be exactly mem_size bytes, so a VM bug that goes one byte past the end
   is out of bounds for ASan and for CompCert's interpreter. The exception is sparse:
   mem is untouched zero pages, or a smaller mapping than mem_size says, for testing
   sizes that cannot exist. Those vectors only touch what is really mapped, and memory
   is neither cleared nor hashed, so the hash field prints as 0. */
/* The buffer hostio copies through, exactly its size so overruns are caught. */
#define NF_TEST_IO_CAP 32
#define NF_TEST_LYING_CAP 7

/* The test byte host. ref/main.ml implements the same function. It answers with each
   input byte plus one, as far as the limit allows, except one capability that claims
   more than it was allowed. */
static uint64_t test_host_io(void *ctx, uint32_t cap, uint64_t arg, uint8_t *buf,
                             uint64_t in_len, uint64_t out_limit, uint64_t *out_len)
{
    uint64_t *world = (uint64_t *)ctx;
    uint64_t ret = arg + 3 * in_len + *world + (uint64_t)cap;
    uint64_t n = in_len;
    uint64_t i;
    *world = *world + 1;
    if (cap == NF_TEST_LYING_CAP) {
        *out_len = out_limit + 1;
        return ret;
    }
    if (n > out_limit) {
        n = out_limit;
    }
    for (i = 0; i < n; i = i + 1) {
        buf[i] = (uint8_t)(buf[i] + 1);
    }
    *out_len = n;
    return ret;
}

static uint8_t test_io_buf[NF_TEST_IO_CAP];

static int run_vector(const uint8_t *code, uint64_t code_len, uint8_t *mem,
                      uint64_t mem_size, uint64_t fuel, uint64_t mask, uint64_t modules, int sparse)
{
    uint8_t granted[64];
    uint64_t world = 0;
    uint64_t hash = 14695981039346656037ULL;
    nf_prog p;
    nf_state s;
    int i;
    uint64_t j;

    for (i = 0; i < 64; i = i + 1) {
        granted[i] = (uint8_t)((mask >> i) & 1);
    }
    for (i = 0; i < NF_NUM_REGS; i = i + 1) {
        s.regs[i] = 0;
    }
    if (!sparse) {
        for (j = 0; j < mem_size; j = j + 1) {
            mem[j] = 0;
        }
    }
    p.code = code;
    p.code_len = code_len;
    p.mem = mem;
    p.mem_size = mem_size;
    p.granted = granted;
    p.granted_len = 64;
    p.host = test_host;
    p.host_ctx = &world;
    p.host_io = test_host_io;
    p.io_buf = test_io_buf;
    p.io_cap = NF_TEST_IO_CAP;
    p.modules = modules;
    s.pc = 0;
    s.fuel = fuel;
    s.halt_code = 0;
    s.status = NF_RUNNING;

#ifdef NF_COVERAGE
    if (!sparse && nf_check(&p, &s) != NF_CHECK_OK) {
        printf("nf_check rejected a valid vector\n");
        return 1;
    }
#endif

    while (s.status == NF_RUNNING) {
#ifdef NF_COVERAGE
        /* Counted after the step, so a malformed encoding does not count as having
           exercised the opcode it starts with. */
        int ran = s.pc < code_len && s.fuel > 0;
        uint8_t op = 0;
        if (ran) {
            op = code[s.pc * NF_INSTR_BYTES];
        }
#endif
        nf_step(&p, &s);
#ifdef NF_COVERAGE
        if (ran && s.status != NF_TRAP_ILLEGAL) {
            nf_decoded[op] = nf_decoded[op] + 1;
            if (s.status == NF_RUNNING || s.status == NF_HALTED) {
                nf_completed[op] = nf_completed[op] + 1;
            }
        }
#endif
    }

    if (sparse) {
        hash = 0;
    } else {
        for (j = 0; j < mem_size; j = j + 1) {
            hash = (hash ^ (uint64_t)mem[j]) * 1099511628211ULL;
        }
    }
    printf("%u %llu %llu %llu %llu", (unsigned)s.status, (unsigned long long)s.halt_code,
           (unsigned long long)s.pc, (unsigned long long)s.fuel, (unsigned long long)world);
    for (i = 0; i < NF_NUM_REGS; i = i + 1) {
        printf(" %llu", (unsigned long long)s.regs[i]);
    }
    printf(" %llu\n", (unsigned long long)hash);
    return 0;
}

#endif
