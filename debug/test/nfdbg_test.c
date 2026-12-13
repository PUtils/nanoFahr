/* Differential test of the engine: reconstruction of any step must match a plain forward run,
   bit for bit, and the host oracle must be replayed (the real host never re-runs in the past).
   Built against build/libnfvm.a. See docs/design/debugger.md. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nfdbg.h"

static void instr(uint8_t *c, uint64_t i, uint8_t op, uint8_t a, uint8_t b, uint8_t cc, uint32_t imm) {
    uint8_t *p = c + i * 8;
    p[0] = op; p[1] = a; p[2] = b; p[3] = cc;
    p[4] = (uint8_t)imm; p[5] = (uint8_t)(imm >> 8); p[6] = (uint8_t)(imm >> 16); p[7] = (uint8_t)(imm >> 24);
}

/* A recorded reference state. */
typedef struct { uint64_t pc, fuel, halt; int status; uint64_t regs[16]; } snap;

static snap grab(nfdbg *d) {
    snap s;
    s.pc = nfdbg_pc(d); s.fuel = nfdbg_fuel(d); s.halt = nfdbg_halt_code(d); s.status = nfdbg_status(d);
    for (int i = 0; i < 16; i++) s.regs[i] = nfdbg_reg(d, i);
    return s;
}

static int same(const snap *a, const snap *b) {
    if (a->pc != b->pc || a->fuel != b->fuel || a->halt != b->halt || a->status != b->status) return 0;
    for (int i = 0; i < 16; i++) if (a->regs[i] != b->regs[i]) return 0;
    return 1;
}

/* host for the oracle test: returns a counter it bumps, ignoring its args. */
static uint64_t counting_host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1) {
    (void)cap; (void)a0; (void)a1;
    uint64_t *n = (uint64_t *)ctx;
    return (*n)++;
}

static void test_countdown(void) {
    uint8_t code[5 * 8];
    instr(code, 0, 2, 1, 0, 0, 5);   /* li   r1, 5          */
    instr(code, 1, 2, 2, 0, 0, 1);   /* li   r2, 1          */
    instr(code, 2, 17, 1, 1, 2, 0);  /* sub  r1, r1, r2     (loop) */
    instr(code, 3, 49, 1, 0, 0, 2);  /* bnz  r1, 2          */
    instr(code, 4, 1, 1, 0, 0, 0);   /* halt r1             */

    nfdbg *d = nfdbg_open(code, 5, 0, NULL, 0, NULL, 0, 0, 0, 1000, 4 /*K*/);
    assert(d);

    /* forward to halt, recording the reference state at every step */
    snap ref[64];
    uint64_t n = 0;
    ref[n++] = grab(d);
    while (nfdbg_status(d) == NF_RUNNING) {
        assert(nfdbg_step_forward(d, 1) == NFDBG_OK);
        assert(n < 64);
        ref[n++] = grab(d);
    }
    uint64_t frontier = nfdbg_frontier(d);
    assert(frontier == n - 1);
    assert(nfdbg_status(d) == NF_HALTED);
    assert(nfdbg_halt_code(d) == 0);         /* r1 reached 0 */
    printf("  countdown: %llu steps, halts with r1=0\n", (unsigned long long)frontier);

    /* seek to every step, in a scrambled order, and require an exact match */
    for (uint64_t pass = 0; pass < 3; pass++) {
        for (uint64_t s = 0; s <= frontier; s++) {
            uint64_t t = (s * 7 + pass * 3) % (frontier + 1);
            assert(nfdbg_seek(d, t) == NFDBG_OK);
            assert(nfdbg_step(d) == t);
            snap got = grab(d);
            assert(same(&got, &ref[t]));
        }
    }

    /* reverse-step from the end back to 0 */
    assert(nfdbg_seek(d, frontier) == NFDBG_OK);
    for (uint64_t s = frontier; s-- > 0;) {
        assert(nfdbg_reverse_step(d) == NFDBG_OK);
        assert(nfdbg_step(d) == s);
        snap got = grab(d);
        assert(same(&got, &ref[s]));
    }
    assert(nfdbg_step(d) == 0);

    /* breakpoint on the loop body (instr 2); continue should stop there each pass */
    nfdbg_break_set(d, 2);
    assert(nfdbg_seek(d, 0) == NFDBG_OK);
    uint64_t hits = 0, prev = 0;
    while (1) {
        assert(nfdbg_continue(d) == NFDBG_OK);
        if (nfdbg_status(d) != NF_RUNNING) break;
        assert(nfdbg_pc(d) == 2);
        assert(nfdbg_step(d) > prev);
        prev = nfdbg_step(d);
        hits++;
        assert(hits < 100);
    }
    printf("  countdown: breakpoint at instr 2 hit %llu times, then halted\n", (unsigned long long)hits);

    /* reverse-continue: from the end, land on the last time pc was at the breakpoint */
    assert(nfdbg_seek(d, frontier) == NFDBG_OK);
    assert(nfdbg_reverse_continue(d) == NFDBG_OK);
    assert(nfdbg_pc(d) == 2);
    uint64_t last_bp = nfdbg_step(d);
    /* and there is no later breakpoint step before the frontier */
    for (uint64_t t = last_bp + 1; t < frontier; t++) {
        assert(nfdbg_seek(d, t) == NFDBG_OK);
        assert(nfdbg_pc(d) != 2);
    }
    printf("  countdown: reverse-continue landed at step %llu (pc=2)\n", (unsigned long long)last_bp);

    nfdbg_close(d);
}

static void test_host_oracle(void) {
    uint8_t code[5 * 8];
    instr(code, 0, 2, 1, 0, 0, 10);  /* li     r1, 10  */
    instr(code, 1, 2, 2, 0, 0, 20);  /* li     r2, 20  */
    instr(code, 2, 64, 0, 0, 0, 7);  /* host   7       -> r0 */
    instr(code, 3, 64, 0, 0, 0, 7);  /* host   7       -> r0 */
    instr(code, 4, 1, 0, 0, 0, 0);   /* halt   r0      */
    uint32_t caps[1] = { 7 };

    uint64_t counter = 0;
    nfdbg *d = nfdbg_open(code, 5, 0, NULL, 0, caps, 1, 0, 0, 1000, 2 /*K*/);
    assert(d);
    nfdbg_set_host(d, counting_host, NULL, &counter);

    /* forward to halt: two host calls, returning 0 then 1, so r0 ends at 1 */
    while (nfdbg_status(d) == NF_RUNNING) assert(nfdbg_step_forward(d, 1) == NFDBG_OK);
    assert(nfdbg_status(d) == NF_HALTED);
    assert(nfdbg_halt_code(d) == 1);
    assert(counter == 2);                 /* the real host ran exactly twice */
    uint64_t frontier = nfdbg_frontier(d);

    /* reconstruct every step many times: the recorded answers must come back, and the real host
       must not run again (counter stays 2). */
    for (uint64_t rep = 0; rep < 5; rep++)
        for (uint64_t s = 0; s <= frontier; s++) {
            assert(nfdbg_seek(d, s) == NFDBG_OK);
            assert(counter == 2);
        }

    /* the register that received the first host answer, reconstructed, is 0 */
    assert(nfdbg_seek(d, 3) == NFDBG_OK);   /* just after the first host call */
    assert(nfdbg_reg(d, 0) == 0);
    assert(nfdbg_seek(d, 4) == NFDBG_OK);   /* after the second */
    assert(nfdbg_reg(d, 0) == 1);
    printf("  host oracle: replayed 0 then 1 across %llu reconstructions; real host ran twice\n",
           (unsigned long long)(5 * (frontier + 1)));

    nfdbg_close(d);
}

int main(void) {
    printf("nfdbg differential test\n");
    test_countdown();
    test_host_oracle();
    printf("ALL OK\n");
    return 0;
}
