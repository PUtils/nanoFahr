/* Runs several instances under one schedule, sharing one host world. Reads one line
   per system: a comma-separated schedule, then for each instance
   ;mem_size fuel granted_mask hexcode. Prints one line per instance, then the world.
   ref/main.ml --sys prints the same from the specification. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_vm.h"

#define MAX_LINE (1 << 22)
#define MAX_INSTANCES 16

static char line[MAX_LINE];
static uint64_t world;

static uint64_t test_host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1)
{
    uint64_t ret = a0 + 3 * a1 + world + (uint64_t)cap;
    (void)ctx;
    world = world + 1;
    return ret;
}

#define NF_TEST_IO_CAP 32
#define NF_TEST_LYING_CAP 7

/* Must match test_host_io in harness.h, with the world shared across instances. */
static uint64_t test_host_io(void *ctx, uint32_t cap, uint64_t arg, uint8_t *buf,
                             uint64_t in_len, uint64_t out_limit, uint64_t *out_len)
{
    uint64_t ret = arg + 3 * in_len + world + (uint64_t)cap;
    uint64_t n = in_len;
    uint64_t i;
    (void)ctx;
    world = world + 1;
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

static int hex_value(char c)
{
    if (c >= '0' && c <= '9') {
        return c - '0';
    }
    return c - 'a' + 10;
}

static void print_instance(const nf_instance *in)
{
    uint64_t hash = 14695981039346656037ULL;
    uint64_t j;
    int r;
    for (j = 0; j < in->prog.mem_size; j = j + 1) {
        hash = (hash ^ (uint64_t)in->prog.mem[j]) * 1099511628211ULL;
    }
    printf("%u %llu %llu %llu", (unsigned)in->state.status, (unsigned long long)in->state.halt_code,
           (unsigned long long)in->state.pc, (unsigned long long)in->state.fuel);
    for (r = 0; r < NF_NUM_REGS; r = r + 1) {
        printf(" %llu", (unsigned long long)in->state.regs[r]);
    }
    printf(" %llu\n", (unsigned long long)hash);
}

int main(void)
{
    while (fgets(line, MAX_LINE, stdin) != NULL) {
        static nf_instance insts[MAX_INSTANCES];
        static uint8_t granted[MAX_INSTANCES][64];
        static uint8_t io_bufs[MAX_INSTANCES][NF_TEST_IO_CAP];
        static uint64_t order[MAX_LINE / 2];
        uint64_t sched_len;
        uint64_t count = 0;
        uint64_t k;
        char *sched = line;
        char *rest = strchr(line, ';');
        char *tok;

        if (rest == NULL) {
            fprintf(stderr, "bad system: %s", line);
            return 2;
        }
        *rest = 0;
        rest = rest + 1;
        world = 0;

        while (rest != NULL) {
            nf_instance *in = &insts[count];
            unsigned long long mem_size, fuel, mask, modules;
            static char hex[MAX_LINE];
            char *next = strchr(rest, ';');
            size_t n = 0;
            size_t i;
            int b;
            uint8_t *code;

            if (next != NULL) {
                *next = 0;
                next = next + 1;
            }
            if (count == MAX_INSTANCES ||
                sscanf(rest, "%llu %llu %llu %llu %s", &mem_size, &fuel, &mask, &modules, hex) != 5) {
                fprintf(stderr, "bad instance: %s\n", rest);
                return 2;
            }
            if (strcmp(hex, "-") != 0) {
                n = strlen(hex) / 2;
            }
            code = malloc(n + 1);
            for (i = 0; i < n; i = i + 1) {
                code[i] = (uint8_t)(hex_value(hex[2 * i]) * 16 + hex_value(hex[2 * i + 1]));
            }
            for (b = 0; b < 64; b = b + 1) {
                granted[count][b] = (uint8_t)((mask >> b) & 1);
            }
            memset(in, 0, sizeof *in);
            in->prog.code = code;
            in->prog.code_len = n / NF_INSTR_BYTES;
            in->prog.mem = mem_size != 0 ? calloc(mem_size, 1) : NULL;
            in->prog.mem_size = mem_size;
            in->prog.granted = granted[count];
            in->prog.granted_len = 64;
            in->prog.host = test_host;
            in->prog.host_io = test_host_io;
            in->prog.io_buf = io_bufs[count];
            in->prog.io_cap = NF_TEST_IO_CAP;
            in->prog.modules = modules;
            in->state.fuel = fuel;
            count = count + 1;
            rest = next;
        }

        if (nf_check_system(insts, count) != NF_CHECK_OK) {
            fprintf(stderr, "nf_check_system rejected a valid system\n");
            return 2;
        }
        sched_len = 0;
        for (tok = strtok(sched, ","); tok != NULL; tok = strtok(NULL, ",")) {
            order[sched_len] = strtoull(tok, NULL, 10);
            sched_len = sched_len + 1;
        }
        if (nf_sys_run(insts, count, order, sched_len) != 0) {
            fprintf(stderr, "schedule names a missing instance\n");
            return 2;
        }
        for (k = 0; k < count; k = k + 1) {
            print_instance(&insts[k]);
        }
        printf("%llu\n", (unsigned long long)world);
        for (k = 0; k < count; k = k + 1) {
            free((void *)insts[k].prog.code);
            free(insts[k].prog.mem);
        }
    }
    return 0;
}
