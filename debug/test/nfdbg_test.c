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

/* Memory reconstruction over block-delta checkpoints: scattered byte stores across several
   4 KiB blocks (one address written twice), reconstructed bit for bit at every step. */
static void test_memory(void) {
    enum { MEM = 5 * 4096 };               /* five blocks */
    uint8_t code[19 * 8];
    instr(code,  0, 2,  2, 0, 0, 0);       /* li   r2, 0            (address base) */
    instr(code,  1, 2,  3, 0, 0, 0x11);    /* li   r3, 0x11         */
    instr(code,  2, 34, 3, 2, 0, 0);       /* sb   r3, [r2+0]       block 0 */
    instr(code,  3, 2,  3, 0, 0, 0x22);    /* li   r3, 0x22         */
    instr(code,  4, 34, 3, 2, 0, 50);      /* sb   r3, [r2+50]      block 0 */
    instr(code,  5, 2,  3, 0, 0, 0x33);    /* li   r3, 0x33         */
    instr(code,  6, 34, 3, 2, 0, 4096);    /* sb   r3, [r2+4096]    block 1 */
    instr(code,  7, 2,  3, 0, 0, 0x44);    /* li   r3, 0x44         */
    instr(code,  8, 34, 3, 2, 0, 8192);    /* sb   r3, [r2+8192]    block 2 */
    instr(code,  9, 2,  3, 0, 0, 0x55);    /* li   r3, 0x55         */
    instr(code, 10, 34, 3, 2, 0, 8200);    /* sb   r3, [r2+8200]    block 2 again */
    instr(code, 11, 2,  3, 0, 0, 0x66);    /* li   r3, 0x66         */
    instr(code, 12, 34, 3, 2, 0, 12288);   /* sb   r3, [r2+12288]   block 3 */
    instr(code, 13, 2,  3, 0, 0, 0x77);    /* li   r3, 0x77         */
    instr(code, 14, 34, 3, 2, 0, 0);       /* sb   r3, [r2+0]       overwrite block 0 */
    instr(code, 15, 2,  3, 0, 0, 0x88);    /* li   r3, 0x88         */
    instr(code, 16, 34, 3, 2, 0, 16384);   /* sb   r3, [r2+16384]   block 4 */
    instr(code, 17, 2,  0, 0, 0, 0);       /* li   r0, 0            */
    instr(code, 18, 1,  0, 0, 0, 0);       /* halt r0               */

    nfdbg *d = nfdbg_open(code, 19, MEM, NULL, 0, NULL, 0, 0, 0, 1000, 3 /*K*/);
    assert(d);

    /* forward to halt, recording state and a full memory image at every step */
    snap ref[64];
    uint8_t *refmem[64];
    uint64_t n = 0;
    ref[n] = grab(d);
    refmem[n] = malloc(MEM); assert(refmem[n]); assert(nfdbg_read_mem(d, 0, refmem[n], MEM) == NFDBG_OK);
    n++;
    while (nfdbg_status(d) == NF_RUNNING) {
        assert(nfdbg_step_forward(d, 1) == NFDBG_OK);
        assert(nfdbg_step(d) == n);
        ref[n] = grab(d);
        refmem[n] = malloc(MEM); assert(refmem[n]);
        assert(nfdbg_read_mem(d, 0, refmem[n], MEM) == NFDBG_OK);
        n++; assert(n < 64);
    }
    uint64_t frontier = nfdbg_frontier(d);
    assert(nfdbg_status(d) == NF_HALTED);

    uint8_t buf[MEM];
    /* scrambled, then strictly reverse: each reconstruction must match memory byte for byte */
    uint64_t order[64];
    for (uint64_t i = 0; i <= frontier; i++) order[i] = (i * 7 + 3) % (frontier + 1);
    for (uint64_t i = 0; i <= frontier; i++) {
        uint64_t t = order[i];
        assert(nfdbg_seek(d, t) == NFDBG_OK);
        snap got = grab(d);
        assert(same(&got, &ref[t]));
        assert(nfdbg_read_mem(d, 0, buf, MEM) == NFDBG_OK);
        assert(memcmp(buf, refmem[t], MEM) == 0);
    }
    for (uint64_t s = frontier + 1; s-- > 0;) {
        assert(nfdbg_seek(d, s) == NFDBG_OK);
        assert(nfdbg_read_mem(d, 0, buf, MEM) == NFDBG_OK);
        assert(memcmp(buf, refmem[s], MEM) == 0);
    }

    /* explicit landmarks: block 0 holds 0x11 after its first store, 0x77 after the overwrite */
    assert(nfdbg_seek(d, 3) == NFDBG_OK && nfdbg_read_mem(d, 0, buf, 1) == NFDBG_OK && buf[0] == 0x11);
    assert(nfdbg_seek(d, 15) == NFDBG_OK && nfdbg_read_mem(d, 0, buf, 1) == NFDBG_OK && buf[0] == 0x77);
    assert(nfdbg_seek(d, frontier) == NFDBG_OK);
    assert(nfdbg_read_mem(d, 16384, buf, 1) == NFDBG_OK && buf[0] == 0x88);
    assert(nfdbg_read_mem(d, 4096, buf, 1) == NFDBG_OK && buf[0] == 0x33);

    for (uint64_t i = 0; i <= frontier; i++) free(refmem[i]);
    nfdbg_close(d);
    printf("  memory: %llu steps across 5 blocks, reconstructed bit-exact (scrambled + reverse)\n",
           (unsigned long long)(frontier + 1));
}

static void write_file(const char *path, const char *text) {
    FILE *f = fopen(path, "wb");
    assert(f);
    fputs(text, f);
    assert(fclose(f) == 0);
}

static void test_source(void) {
    uint8_t code[5 * 8];
    instr(code, 0, 2, 1, 0, 0, 5);   /* li   r1, 5          */
    instr(code, 1, 2, 2, 0, 0, 1);   /* li   r2, 1          */
    instr(code, 2, 17, 1, 1, 2, 0);  /* sub  r1, r1, r2     */
    instr(code, 3, 49, 1, 0, 0, 2);  /* bnz  r1, 2          */
    instr(code, 4, 1, 1, 0, 0, 0);   /* halt r1             */

    const char *dbgpath = "nfdbg_src_tmp.nfdbg";
    write_file(dbgpath,
        "nfdbg 1\n"
        "producer test 1\n"
        "target code_len 5\n"
        "file 0 countdown.nfahr\n"
        "line 0 0 1 1 1 12\n"
        "line 1 0 2 1 2 12\n"
        "line 2 0 3 1 3 20\n"
        "line 4 0 5 1 5 10\n"
        "var 0 5 reg 1 u64 counter\n"
        "fun 0 0 5 0 1 main\n"
        "frame convention=jal ret_reg=15\n");

    nfdbg *d = nfdbg_open(code, 5, 0, NULL, 0, NULL, 0, 0, 0, 1000, 4);
    assert(d);
    assert(!nfdbg_has_debug(d));
    assert(nfdbg_frame_ret_reg(d) == -1);           /* none before load */
    assert(nfdbg_load_debug(d, dbgpath) == NFDBG_OK);
    assert(nfdbg_has_debug(d));
    assert(nfdbg_frame_ret_reg(d) == 15);            /* from the frame record */

    /* at step 0: pc 0 -> line 1, function main, local `counter`=r1=0 */
    assert(nfdbg_seek(d, 0) == NFDBG_OK);
    nfdbg_span sp;
    assert(nfdbg_src(d, &sp) && sp.line == 1 && sp.col == 1 && sp.end_col == 12);
    assert(nfdbg_file_path(d, 0) && strcmp(nfdbg_file_path(d, 0), "countdown.nfahr") == 0);
    assert(nfdbg_func_name(d) && strcmp(nfdbg_func_name(d), "main") == 0);
    assert(nfdbg_local_count(d) == 1);
    nfdbg_local v;
    assert(nfdbg_local_at(d, 0, &v));
    assert(strcmp(v.name, "counter") == 0 && v.in_reg && v.reg == 1 && v.value == 0);

    /* step a source line: from line 1 we land on line 2, and counter becomes 5 */
    assert(nfdbg_step_line(d) == NFDBG_OK);
    assert(nfdbg_src(d, &sp) && sp.line == 2);
    assert(nfdbg_local_at(d, 0, &v) && v.value == 5);

    /* run to the end so the full step history exists to seek within */
    assert(nfdbg_seek(d, 0) == NFDBG_OK);
    while (nfdbg_status(d) == NF_RUNNING) assert(nfdbg_step_forward(d, 1) == NFDBG_OK);

    /* the RLE: instruction 3 has no line row, so it shares instruction 2's line 3 */
    assert(nfdbg_seek(d, 0) == NFDBG_OK);
    uint64_t pc3 = 0;
    for (uint64_t s = 0; s <= nfdbg_frontier(d); s++) {
        assert(nfdbg_seek(d, s) == NFDBG_OK);
        if (nfdbg_pc(d) == 3) { pc3 = s; break; }
    }
    assert(nfdbg_seek(d, pc3) == NFDBG_OK && nfdbg_pc(d) == 3);
    assert(nfdbg_src(d, &sp) && sp.line == 3);     /* RLE: inherited from instr 2 */

    /* reverse-step a source line back to line 1 */
    assert(nfdbg_seek(d, 0) == NFDBG_OK);
    nfdbg_step_line(d);                             /* now on line 2 */
    assert(nfdbg_src(d, &sp) && sp.line == 2);
    nfdbg_reverse_step_line(d);
    assert(nfdbg_src(d, &sp) && sp.line == 1);

    nfdbg_close(d);

    /* a stale sidecar (wrong code_len) is refused */
    const char *stale = "nfdbg_stale_tmp.nfdbg";
    write_file(stale, "nfdbg 1\ntarget code_len 99\n");
    nfdbg *e = nfdbg_open(code, 5, 0, NULL, 0, NULL, 0, 0, 0, 1000, 4);
    assert(e);
    assert(nfdbg_load_debug(e, stale) == NFDBG_RANGE);
    assert(!nfdbg_has_debug(e));
    nfdbg_close(e);

    remove(dbgpath);
    remove(stale);
    printf("  source level: line table, function, local `counter`, line-step both ways, frame ret_reg, stale-sidecar guard\n");
}

int main(void) {
    printf("nfdbg differential test\n");
    test_countdown();
    test_host_oracle();
    test_memory();
    test_source();
    printf("ALL OK\n");
    return 0;
}
