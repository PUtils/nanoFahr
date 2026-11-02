/* nf_check must accept a correct setup and reject each way of breaking the rules
   in nf_vm.h. The first case is the escape the rules exist to prevent, shown
   running: memory overlapping the capability table lets a program with no
   capabilities grant itself one. */
#include <stdio.h>
#include <string.h>
#include "nf_vm.h"

static int host_calls;

static uint64_t count_host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1)
{
    (void)ctx; (void)cap; (void)a0; (void)a1;
    host_calls = host_calls + 1;
    return 42;
}

static uint8_t code[64];
static uint8_t mem[64];
static uint8_t granted[8];
static nf_state state;
static int failures;

static void put(int i, uint8_t op, uint8_t a, uint8_t b, uint32_t imm)
{
    uint8_t *c = code + i * NF_INSTR_BYTES;
    c[0] = op; c[1] = a; c[2] = b; c[3] = 0;
    c[4] = (uint8_t)imm; c[5] = (uint8_t)(imm >> 8);
    c[6] = (uint8_t)(imm >> 16); c[7] = (uint8_t)(imm >> 24);
}

static void good(nf_prog *p)
{
    p->code = code; p->code_len = 8;
    p->mem = mem; p->mem_size = sizeof mem;
    p->granted = granted; p->granted_len = sizeof granted;
    p->host = count_host; p->host_ctx = NULL;
}

static void expect(const char *name, int got, int want)
{
    if (got != want) {
        printf("FAIL api: %s: got %d, want %d\n", name, got, want);
        failures = failures + 1;
    }
}

int main(void)
{
    nf_prog p;
    int cases = 0;

    /* The escape: li r1, 1; store8 r1 -> [r2]; host 0; halt, with memory placed
       on top of the capability table. Without nf_check this runs. */
    memset(code, 0, sizeof code);
    memset(granted, 0, sizeof granted);
    put(0, 2, 1, 0, 1);
    put(1, 34, 1, 2, 0);
    put(2, 64, 0, 0, 0);
    put(3, 1, 0, 0, 0);
    good(&p);
    p.mem = granted;
    p.mem_size = sizeof granted;
    memset(&state, 0, sizeof state);
    state.fuel = 10;
    while (state.status == NF_RUNNING) {
        nf_step(&p, &state);
    }
    expect("the overlap escape really works without the check", host_calls, 1);
    expect("nf_check catches that overlap", nf_check(&p, &state), NF_CHECK_OVERLAP);
    cases = cases + 2;

    good(&p); expect("a correct setup passes", nf_check(&p, &state), NF_CHECK_OK);
    good(&p); p.mem = (uint8_t *)code; expect("memory over code", nf_check(&p, &state), NF_CHECK_OVERLAP);
    good(&p); p.mem = (uint8_t *)&state; p.mem_size = sizeof state; expect("memory over state", nf_check(&p, &state), NF_CHECK_OVERLAP);
    good(&p); p.mem = (uint8_t *)&p; p.mem_size = sizeof p; expect("memory over nf_prog", nf_check(&p, &state), NF_CHECK_OVERLAP);
    good(&p); p.granted = (const uint8_t *)&state; expect("capabilities over state", nf_check(&p, &state), NF_CHECK_OVERLAP);
    good(&p); p.code = (const uint8_t *)&state; p.code_len = 1; expect("code over state", nf_check(&p, &state), NF_CHECK_OVERLAP);
    good(&p); p.mem = NULL; expect("null memory with a size", nf_check(&p, &state), NF_CHECK_NULL);
    good(&p); p.code = NULL; expect("null code with a length", nf_check(&p, &state), NF_CHECK_NULL);
    good(&p); p.granted = NULL; expect("null table with a length", nf_check(&p, &state), NF_CHECK_NULL);
    good(&p); p.host = NULL; expect("capabilities with no host", nf_check(&p, &state), NF_CHECK_NULL);
    good(&p); p.code_len = 0x2000000000000001ULL; expect("code too long", nf_check(&p, &state), NF_CHECK_SIZE);
    good(&p); p.mem_size = 0xFFFFFFFFFFFFFFFFULL; expect("memory wraps the address space", nf_check(&p, &state), NF_CHECK_SIZE);
    good(&p); p.mem = NULL; p.mem_size = 0; expect("no memory at all is fine", nf_check(&p, &state), NF_CHECK_OK);
    good(&p); p.granted = NULL; p.granted_len = 0; p.host = NULL; expect("no capabilities and no host is fine", nf_check(&p, &state), NF_CHECK_OK);
    cases = cases + 14;

    if (failures != 0) {
        return 1;
    }
    printf("PASS api: %d cases, overlap escape demonstrated and rejected\n", cases);
    return 0;
}
