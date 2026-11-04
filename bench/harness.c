/* Runs every tier on every program and prints one line per result: the best of RUNS times,
   and whether it ended in exactly the state the proved nf_step ends in. A tier that does not
   match has done less work than it was asked to, so its time means nothing. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "bench.h"
#include "nf_file.h"

#define START_FUEL 1000000000000ULL

typedef struct loaded {
    const char *name;
    uint64_t (*native)(void);
    uint8_t *file;
    nf_image img;
    nf_prog prog;
    nf_slot *plain;
    nf_slot *fused;
} loaded;

static double now(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec / 1e9;
}

static uint64_t fnv(uint64_t h, const uint8_t *b, uint64_t n)
{
    uint64_t i;
    for (i = 0; i < n; i = i + 1) {
        h = (h ^ b[i]) * 0x100000001B3ULL;
    }
    return h;
}

static uint64_t state_hash(const nf_prog *p, const nf_state *s, int with_fuel)
{
    uint64_t h = 0xCBF29CE484222325ULL;
    h = fnv(h, (const uint8_t *)s->regs, sizeof(s->regs));
    h = fnv(h, (const uint8_t *)&s->pc, sizeof(s->pc));
    if (with_fuel) {
        h = fnv(h, (const uint8_t *)&s->fuel, sizeof(s->fuel));
    }
    h = fnv(h, (const uint8_t *)&s->halt_code, sizeof(s->halt_code));
    h = fnv(h, (const uint8_t *)&s->status, sizeof(s->status));
    h = fnv(h, p->mem, p->mem_size);
    return h;
}

static void reset(const loaded *l, nf_state *s)
{
    memset(s, 0, sizeof(*s));
    s->fuel = START_FUEL;
    nf_init_mem(l->file, &l->img, l->prog.mem);
}

static uint64_t word_host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1)
{
    (void)ctx; (void)cap; (void)a0; (void)a1;
    return 0;
}

static uint64_t byte_host(void *ctx, uint32_t cap, uint64_t arg, uint8_t *buf,
                          uint64_t in_len, uint64_t out_limit, uint64_t *out_len)
{
    (void)ctx; (void)cap; (void)arg; (void)buf; (void)in_len; (void)out_limit;
    *out_len = 0;
    return 0;
}

static void load(loaded *l, const char *path)
{
    static uint8_t granted[1];
    nf_limits lim;
    uint64_t len;
    FILE *f = fopen(path, "rb");
    if (f == NULL) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    len = (uint64_t)ftell(f);
    fseek(f, 0, SEEK_SET);
    l->file = malloc(len);
    if (l->file == NULL || fread(l->file, 1, len, f) != len) { fprintf(stderr, "cannot read %s\n", path); exit(2); }
    fclose(f);
    lim.max_code = 1000000; lim.max_mem = 1 << 24; lim.max_io = 1 << 16; lim.max_caps = 8; lim.allow_modules = NF_MODULES_BUILT;
    if (nf_parse(l->file, len, &lim, &l->img) != NF_FILE_OK) { fprintf(stderr, "bad file %s\n", path); exit(2); }
    memset(&l->prog, 0, sizeof(l->prog));
    l->prog.code = l->file + l->img.code_off;
    l->prog.code_len = l->img.code_len;
    l->prog.mem = malloc(l->img.mem_size + 8);
    l->prog.mem_size = l->img.mem_size;
    l->prog.granted = granted;
    l->prog.granted_len = 1;
    l->prog.host = word_host;
    l->prog.host_io = byte_host;
    l->prog.io_buf = malloc(16);
    l->prog.io_cap = 16;
    l->plain = malloc(sizeof(nf_slot) * l->img.code_len);
    l->fused = malloc(sizeof(nf_slot) * l->img.code_len);
    nf_predecode(&l->prog, l->plain, 0);
    nf_predecode(&l->prog, l->fused, 1);
}

static void report(const char *prog, const char *kind, const char *name, double best, double base, uint64_t steps, const char *match)
{
    printf("%-7s %-5s %-14s %8.3f s %7.2f x %7.2f ns/step  %s\n",
           prog, kind, name, best, best / base, best * 1e9 / (double)steps, match);
    fflush(stdout);
}

int main(int argc, char **argv)
{
    static loaded progs[4] = {
        {"sieve", native_sieve}, {"matmul", native_matmul}, {"fib", native_fib}, {"hash", native_hash}
    };
    /* Static: CompCert's Apple Silicon defect, see tests/stack_audit.py. */
    static char path[512];
    static nf_state s;
    int runs;
    int bad = 0;
    int i;
    if (argc < 3) { fprintf(stderr, "usage: bench DIR RUNS\n"); return 2; }
    runs = atoi(argv[2]);
    for (i = 0; i < 4; i = i + 1) {
        loaded *l = &progs[i];
        uint64_t ref, ref_nofuel, steps, want, nat = 0;
        double base = 1e30, t;
        uint64_t k;
        int r;
        snprintf(path, sizeof(path), "%s/%s.nfb", argv[1], l->name);
        load(l, path);

        for (r = 0; r < runs; r = r + 1) {
            t = now();
            nat = l->native();
            t = now() - t;
            if (t < base) { base = t; }
        }

        reset(l, &s);
        while (s.status == NF_RUNNING) { nf_step(&l->prog, &s); }
        ref = state_hash(&l->prog, &s, 1);
        ref_nofuel = state_hash(&l->prog, &s, 0);
        steps = START_FUEL - s.fuel;
        want = s.halt_code;
        if (s.status != NF_HALTED) { fprintf(stderr, "%s: status %u, pc %llu\n", l->name, s.status, (unsigned long long)s.pc); return 1; }
        if (nat != want) {
            fprintf(stderr, "%s: native says %llu, the program %llu\n", l->name, (unsigned long long)nat, (unsigned long long)want);
            bad = 1;
        }
        report(l->name, "c", "native", base, base, steps, nat == want ? "same answer" : "WRONG ANSWER");

        for (k = 0; k < nf_tier_count; k = k + 1) {
            const nf_tier *ti = &nf_tiers[k];
            const char *m;
            double best = 1e30;
            for (r = 0; r < runs; r = r + 1) {
                reset(l, &s);
                t = now();
                ti->run(&l->prog, &s, ti->fuse ? l->fused : l->plain);
                t = now() - t;
                if (t < best) { best = t; }
            }
            if (state_hash(&l->prog, &s, 1) == ref) {
                m = "exact";
            } else if (ti->name[0] == '-' && strcmp(ti->name, "-bounds") == 0) {
                m = "MISMATCH";
            } else if (ti->name[0] == '-' && state_hash(&l->prog, &s, 0) == ref_nofuel) {
                m = "exact but fuel";
            } else {
                m = "MISMATCH";
            }
            if (strcmp(m, "MISMATCH") == 0) { bad = 1; }
            report(l->name, "interp", ti->name, best, base, steps, m);
        }

        for (k = 0; k < nf_aot_count; k = k + 1) {
            const nf_aot *a = &nf_aots[k];
            const char *m;
            int priced = strstr(a->variant, "nofuel") != NULL;
            double best = 1e30;
            if (strcmp(a->program, l->name) != 0) { continue; }
            for (r = 0; r < runs; r = r + 1) {
                reset(l, &s);
                t = now();
                a->run(&l->prog, &s);
                t = now() - t;
                if (t < best) { best = t; }
            }
            if (state_hash(&l->prog, &s, !priced) == (priced ? ref_nofuel : ref)) {
                m = priced ? "exact but fuel" : "exact";
            } else {
                m = "MISMATCH";
                bad = 1;
            }
            report(l->name, "aot", a->variant, best, base, steps, m);
        }
    }
    return bad;
}
