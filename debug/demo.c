/* A worked debugging session on the proven VM: run a countdown loop to the end, then walk it
   backward step by step, seek to an arbitrary point, and reverse-continue to a breakpoint. Built
   against build/libnfvm.a. See docs/design/debugger.md. */
#include <stdint.h>
#include <stdio.h>
#include "nfdbg.h"

static void instr(uint8_t *c, uint64_t i, uint8_t op, uint8_t a, uint8_t b, uint8_t cc, uint32_t imm) {
    uint8_t *p = c + i * 8;
    p[0] = op; p[1] = a; p[2] = b; p[3] = cc;
    p[4] = (uint8_t)imm; p[5] = (uint8_t)(imm >> 8); p[6] = (uint8_t)(imm >> 16); p[7] = (uint8_t)(imm >> 24);
}

static const char *status_name(int s) {
    static const char *n[] = { "running", "halted", "bad-pc", "illegal", "mem-fault",
                               "div-zero", "bad-cap", "out-of-fuel", "io-too-large", "host-fault" };
    return (s >= 0 && s < 10) ? n[s] : "?";
}

static void show(nfdbg *d, const char *tag) {
    printf("  %-16s step=%-2llu pc=%llu  r1=%lld  [%s]\n", tag,
           (unsigned long long)nfdbg_step(d), (unsigned long long)nfdbg_pc(d),
           (long long)nfdbg_reg(d, 1), status_name(nfdbg_status(d)));
}

int main(void) {
    uint8_t code[5 * 8];
    instr(code, 0, 2, 1, 0, 0, 5);   /* li   r1, 5          */
    instr(code, 1, 2, 2, 0, 0, 1);   /* li   r2, 1          */
    instr(code, 2, 17, 1, 1, 2, 0);  /* sub  r1, r1, r2     (loop) */
    instr(code, 3, 49, 1, 0, 0, 2);  /* bnz  r1, 2          */
    instr(code, 4, 1, 1, 0, 0, 0);   /* halt r1             */

    nfdbg *d = nfdbg_open(code, 5, 0, NULL, 0, NULL, 0, 0, 0, 1000, 4);
    if (!d) { fprintf(stderr, "open failed\n"); return 1; }

    printf("forward to the end:\n");
    while (nfdbg_status(d) == NF_RUNNING) {
        nfdbg_step_forward(d, 1);
        show(d, "step");
    }
    uint64_t end = nfdbg_frontier(d);
    printf("halted at step %llu, exit code %llu\n\n", (unsigned long long)end,
           (unsigned long long)nfdbg_halt_code(d));

    printf("now walk it backward (time travel):\n");
    while (nfdbg_step(d) > 0) {
        nfdbg_reverse_step(d);
        show(d, "reverse-step");
    }
    printf("\n");

    printf("seek straight to step 6:\n");
    nfdbg_seek(d, 6);
    show(d, "seek 6");
    printf("\n");

    printf("breakpoint at instr 2; reverse-continue from the end:\n");
    nfdbg_break_set(d, 2);
    nfdbg_seek(d, end);
    nfdbg_reverse_continue(d);
    show(d, "reverse-cont");

    nfdbg_close(d);
    return 0;
}
