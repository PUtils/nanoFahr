/* The conformance harness for web/nf_vm.c, as the retired C VM's tests/nf_run.c, in the line format of tests/conformance.py:
   one vector per line, "mem_size fuel granted_mask modules hexcode", "-" for no code. Prints each final state as the reference
   does. Built natively and for WebAssembly by web/test/run.sh. Test code only. */
#define _DEFAULT_SOURCE /* glibc hides MAP_ANON and MAP_NORESERVE under -std=c11 without it */
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#include "harness.h"

#define MAX_LINE (8 << 20)

/* Above this, memory is sparse: see run_vector. */
#define SPARSE_ABOVE (1ULL << 24)
#define SPARSE_MAP (1ULL << 36)

static char line[MAX_LINE];
static char hex[MAX_LINE];
static uint8_t code[MAX_LINE / 2];

static int hex_value(char c)
{
    if (c >= '0' && c <= '9') {
        return c - '0';
    }
    if (c >= 'a' && c <= 'f') {
        return c - 'a' + 10;
    }
    return -1;
}

int main(void)
{
    while (fgets(line, MAX_LINE, stdin) != NULL) {
        unsigned long long mem_size;
        unsigned long long fuel;
        unsigned long long mask;
        unsigned long long modules;
        size_t n = 0;
        size_t i;
        uint8_t *mem = NULL;
        int sparse;
        unsigned long long mapped = 0;

        if (sscanf(line, "%llu %llu %llu %llu %s", &mem_size, &fuel, &mask, &modules, hex) != 5) {
            fprintf(stderr, "bad vector: %s", line);
            return 2;
        }
        if (strcmp(hex, "-") != 0) {
            n = strlen(hex) / 2;
            for (i = 0; i < n; i = i + 1) {
                int hi = hex_value(hex[2 * i]);
                int lo = hex_value(hex[2 * i + 1]);
                if (hi < 0 || lo < 0) {
                    fprintf(stderr, "bad hex: %s", line);
                    return 2;
                }
                code[i] = (uint8_t)(hi * 16 + lo);
            }
        }
        if (n % NF_INSTR_BYTES != 0) {
            fprintf(stderr, "code is not a whole number of instructions: %s", line);
            return 2;
        }
        sparse = mem_size > SPARSE_ABOVE;
        if (sparse) {
            void *m;
            mapped = mem_size < SPARSE_MAP ? mem_size : SPARSE_MAP;
            m = mmap(NULL, mapped, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE | MAP_NORESERVE, -1, 0);
            if (m == MAP_FAILED) {
                fprintf(stderr, "could not map %llu bytes\n", mapped);
                return 2;
            }
            mem = m;
        } else if (mem_size != 0) {
            mem = malloc(mem_size);
            if (mem == NULL) {
                fprintf(stderr, "out of memory for %llu bytes\n", mem_size);
                return 2;
            }
        }
        if (run_vector(code, n / NF_INSTR_BYTES, mem, mem_size, fuel, mask, modules, sparse) != 0) {
            return 2;
        }
        if (sparse) {
            munmap(mem, mapped);
        } else {
            free(mem);
        }
    }

    return 0;
}
