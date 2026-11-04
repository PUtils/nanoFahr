/* What floating point costs without floating point instructions. Runs the two routines in
   bench/programs on random ordinary numbers, checks every answer against the hardware, and
   counts instructions. Usage: softfloat ADD.nfb MUL.nfb */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_vm.h"
#include "nf_file.h"

typedef union { double d; uint64_t u; } du;
static uint64_t rs = 88172645463325252ULL;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static uint64_t ordinary(void)
{
    uint64_t sign = rnd() >> 63;
    uint64_t e = 1023 + rnd() % 60 - 30;
    return (sign << 63) | (e << 52) | (rnd() >> 12);
}

static uint64_t wh(void *c, uint32_t k, uint64_t x, uint64_t y) { (void)c; (void)k; (void)x; (void)y; return 0; }
static uint64_t bh(void *c, uint32_t k, uint64_t g, uint8_t *b, uint64_t i, uint64_t l, uint64_t *o)
{ (void)c; (void)k; (void)g; (void)b; (void)i; (void)l; *o = 0; return 0; }

static uint8_t *load(const char *path, nf_image *img)
{
    static const uint8_t none = 0;
    nf_limits lim;
    FILE *f = fopen(path, "rb");
    uint8_t *data;
    long len;
    if (f == NULL) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END); len = ftell(f); fseek(f, 0, SEEK_SET);
    data = malloc((size_t)len);
    if (data == NULL || fread(data, 1, (size_t)len, f) != (size_t)len) { exit(2); }
    fclose(f);
    (void)none;
    lim.max_code = 100000; lim.max_mem = 1 << 20; lim.max_io = 1 << 10; lim.max_caps = 8; lim.allow_modules = NF_MODULES_BUILT;
    if (nf_parse(data, (uint64_t)len, &lim, img) != NF_FILE_OK) { fprintf(stderr, "bad file %s\n", path); exit(2); }
    return data;
}

static int measure(const char *name, const char *path, int mul)
{
    static const uint8_t granted[1] = {0};
    static uint8_t mem[8], io[8];
    static nf_prog p;
    static nf_state s;
    nf_image img;
    uint8_t *file = load(path, &img);
    uint64_t total = 0, most = 0, n = 0, i;
    memset(&p, 0, sizeof(p));
    p.code = file + img.code_off; p.code_len = img.code_len; p.mem = mem; p.mem_size = 8;
    p.granted = granted; p.granted_len = 1; p.host = wh; p.host_io = bh; p.io_buf = io; p.io_cap = 8;
    for (i = 0; i < 2000000; i = i + 1) {
        du a, b, r;
        a.u = ordinary(); b.u = ordinary();
        r.d = mul ? a.d * b.d : a.d + b.d;
        if (!mul && r.d == 0.0) { continue; }
        if (((r.u >> 52) & 2047) == 0) { continue; }
        memset(&s, 0, sizeof(s));
        s.regs[1] = a.u; s.regs[2] = b.u; s.fuel = 100000;
        while (s.status == NF_RUNNING) { nf_step(&p, &s); }
        if (s.status != NF_HALTED || s.halt_code != r.u) {
            fprintf(stderr, "%s: %016llx %016llx: got %016llx (status %u), want %016llx\n", name,
                    (unsigned long long)a.u, (unsigned long long)b.u, (unsigned long long)s.halt_code, s.status, (unsigned long long)r.u);
            return 1;
        }
        total = total + (100000 - s.fuel);
        if (100000 - s.fuel > most) { most = 100000 - s.fuel; }
        n = n + 1;
    }
    printf("%s: %llu cases agree with the hardware, %.1f instructions on average, %llu at most\n", name,
           (unsigned long long)n, (double)total / (double)n, (unsigned long long)most);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 3) { return 2; }
    if (measure("soft add", argv[1], 0) != 0) { return 1; }
    return measure("soft mul", argv[2], 1);
}
