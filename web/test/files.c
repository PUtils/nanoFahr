/* web/nfweb.c on whole files, in the line format of hol/vm/test/nfrun_ffi.c, so hol/vm/test/files.py compares it with the runner
   proved in HOL4: reads "fuel max_code max_mem max_io max_caps allow_modules allow_hex file_hex", "-" for no bytes, and prints what
   nfw_done is given and the number of host calls, "kind x y pc world", then after a run the registers and a hash of memory. The hosts
   are the test hosts of hol/vm/test/nfrun_ffi.c. One line per process run, as nfruntest. Test code only. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_vm.h"

int nfw_start(const uint8_t *file, uint64_t len, uint64_t fuel, const uint8_t *allow, uint64_t allow_len, const uint64_t *limits);
int nfw_run(uint64_t steps);
const nf_state *nfw_state(void);
const uint8_t *nfw_memory(void);

static uint64_t world;
static uint64_t mem_size;

static uint8_t *from_hex(const char *hex, uint64_t *n)
{
    size_t chars = strcmp(hex, "-") == 0 ? 0 : strlen(hex);
    uint8_t *b = malloc(chars / 2 + 1);
    size_t i;
    for (i = 0; i < chars / 2; i++) {
        unsigned v;
        sscanf(hex + 2 * i, "%2x", &v);
        b[i] = (uint8_t)v;
    }
    *n = chars / 2;
    return b;
}

uint64_t nfw_host(uint32_t cap, uint64_t a0, uint64_t a1)
{
    uint64_t r = a0 + 3 * a1 + world + cap;
    world = world + 1;
    return r;
}

uint64_t nfw_hostio(uint32_t cap, uint64_t arg, uint8_t *buf, uint64_t in_len, uint64_t out_limit, uint64_t *out_len)
{
    uint64_t r = arg + 3 * in_len + world + cap;
    uint64_t n = in_len;
    uint64_t i;
    world = world + 1;
    if (cap == 7) {
        *out_len = out_limit + 1;
        return r;
    }
    if (n > out_limit) {
        n = out_limit;
    }
    for (i = 0; i < n; i++) {
        buf[i] = (uint8_t)(buf[i] + 1);
    }
    *out_len = n;
    return r;
}

void nfw_done(uint32_t kind, uint64_t x, uint64_t y, uint64_t pc)
{
    printf("%u %llu %llu %llu %llu", kind, (unsigned long long)x, (unsigned long long)y, (unsigned long long)pc,
           (unsigned long long)world);
    if (kind == 0) {
        const nf_state *s = nfw_state();
        const uint8_t *m = nfw_memory();
        uint64_t hash = 0xcbf29ce484222325ULL;
        uint64_t j;
        int r;
        for (r = 0; r < NF_NUM_REGS; r++) {
            printf(" %llu", (unsigned long long)s->regs[r]);
        }
        for (j = 0; j < mem_size; j++) {
            hash = (hash ^ m[j]) * 1099511628211ULL;
        }
        printf(" %llu", (unsigned long long)hash);
    }
    printf("\n");
    fflush(stdout);
}

int main(void)
{
    static char line[1 << 24], ah[1 << 23], fh[1 << 23];
    unsigned long long v[6];
    uint64_t lim[5];
    uint64_t alen, flen;
    uint8_t *allow, *file;
    int i;
    if (!fgets(line, sizeof line, stdin) ||
        sscanf(line, "%llu %llu %llu %llu %llu %llu %s %s", &v[0], &v[1], &v[2], &v[3], &v[4], &v[5], ah, fh) != 8) {
        fprintf(stderr, "bad vector\n");
        return 2;
    }
    for (i = 0; i < 5; i++) {
        lim[i] = v[i + 1];
    }
    allow = from_hex(ah, &alen);
    file = from_hex(fh, &flen);
    if (flen >= 24) {
        for (i = 7; i >= 0; i--) {
            mem_size = (mem_size << 8) | file[16 + i];
        }
    }
    if (nfw_start(file, flen, v[0], allow, alen, lim)) {
        while (nfw_run(1000)) {
        }
    }
    return 0;
}
