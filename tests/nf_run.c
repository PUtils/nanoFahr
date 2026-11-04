/* Reads one vector per line: mem_size fuel granted_mask hexcode (or "-" for no
   code). Prints each final state, and with -c per-opcode counts on stderr: how many
   times it decoded, and how many times it also finished without trapping. */
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define NF_COVERAGE
static unsigned long long nf_decoded[256];
static unsigned long long nf_completed[256];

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

int main(int argc, char **argv)
{
    int show_coverage = argc > 1 && strcmp(argv[1], "-c") == 0;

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

    if (show_coverage) {
        int i;
        for (i = 0; i < 256; i = i + 1) {
            if (nf_decoded[i] != 0) {
                fprintf(stderr, "op %d %llu %llu\n", i, nf_decoded[i], nf_completed[i]);
            }
        }
    }
    return 0;
}
