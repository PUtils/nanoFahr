/* The same four workloads written directly in C, as the baseline. Each returns what the
   nanoFahr program halts with, which the harness compares. */
#include <stdint.h>
#include <stdint.h>

#define SIEVE_N 65536
static uint8_t sieve_mem[SIEVE_N];

uint64_t native_sieve(void)
{
    uint64_t count = 0;
    int rep;
    for (rep = 0; rep < 200; rep = rep + 1) {
        uint64_t i;
        for (i = 0; i < SIEVE_N; i = i + 1) {
            sieve_mem[i] = 0;
        }
        count = 0;
        for (i = 2; i < SIEVE_N; i = i + 1) {
            if (sieve_mem[i] == 0) {
                uint64_t m;
                count = count + 1;
                for (m = i * i; m < SIEVE_N; m = m + i) {
                    sieve_mem[m] = 1;
                }
            }
        }
    }
    return count;
}

#define MAT_N 100
static uint64_t mat_a[MAT_N][MAT_N];
static uint64_t mat_b[MAT_N][MAT_N];
static uint64_t mat_c[MAT_N][MAT_N];

uint64_t native_matmul(void)
{
    uint64_t last = 0;
    int rep;
    for (rep = 25; rep > 0; rep = rep - 1) {
        int i, j, k;
        for (i = 0; i < MAT_N; i = i + 1) {
            for (j = 0; j < MAT_N; j = j + 1) {
                mat_a[i][j] = (uint64_t)(i + j + rep);
                mat_b[i][j] = (uint64_t)(i ^ j) + 1;
                mat_c[i][j] = 0;
            }
        }
        for (i = 0; i < MAT_N; i = i + 1) {
            for (k = 0; k < MAT_N; k = k + 1) {
                uint64_t x = mat_a[i][k];
                for (j = 0; j < MAT_N; j = j + 1) {
                    mat_c[i][j] = mat_c[i][j] + mat_b[k][j] * x;
                }
            }
        }
        last = mat_c[MAT_N - 1][MAT_N - 1];
    }
    return last;
}

static uint64_t fib(uint64_t n)
{
    if (n < 2) {
        return n;
    }
    return fib(n - 1) + fib(n - 2);
}

uint64_t native_fib(void)
{
    return fib(35);
}

#define HASH_N 65536
static uint8_t hash_mem[HASH_N];

uint64_t native_hash(void)
{
    uint64_t h = 0;
    uint64_t x = 12345;
    uint64_t i;
    int rep;
    for (i = 0; i < HASH_N; i = i + 1) {
        x = x * 1103515245ULL + 1;
        hash_mem[i] = (uint8_t)x;
    }
    for (rep = 0; rep < 600; rep = rep + 1) {
        h = 0xCBF29CE484222325ULL;
        for (i = 0; i < HASH_N; i = i + 1) {
            h = (h ^ hash_mem[i]) * 0x100000001B3ULL;
        }
        hash_mem[h & 65535] = (uint8_t)h;
    }
    return h;
}

#define COPY_N 65536
static uint8_t copy_mem[2 * COPY_N];

uint64_t native_copy(void)
{
    uint64_t x = 12345;
    uint64_t i;
    int rep;
    for (i = 0; i < COPY_N; i = i + 1) {
        x = x * 1103515245ULL + 1;
        copy_mem[i] = (uint8_t)x;
    }
    for (rep = 400; rep > 0; rep = rep - 1) {
        for (i = 0; i < COPY_N; i = i + 1) {
            copy_mem[COPY_N + i] = copy_mem[i];
        }
        copy_mem[((uint64_t)rep * 7) & 65535] = (uint8_t)(copy_mem[COPY_N + rep] + 1);
    }
    return copy_mem[COPY_N + 54321];
}

#define HIST_N 65536
static uint8_t hist_mem[HIST_N];
static uint64_t hist_count[256];

uint64_t native_hist(void)
{
    uint64_t x = 12345;
    uint64_t i;
    int rep;
    for (i = 0; i < 256; i = i + 1) {
        hist_count[i] = 0;
    }
    for (i = 0; i < HIST_N; i = i + 1) {
        x = x * 1103515245ULL + 1;
        hist_mem[i] = (uint8_t)x;
    }
    for (rep = 300; rep > 0; rep = rep - 1) {
        for (i = 0; i < HIST_N; i = i + 1) {
            hist_count[hist_mem[i]] = hist_count[hist_mem[i]] + 1;
        }
        hist_mem[rep] = (uint8_t)hist_count[rep & 255];
    }
    return hist_count[90];
}

#define SORT_N 1000
static uint64_t sort_a[SORT_N];

uint64_t native_sort(void)
{
    uint64_t x = 12345;
    int rep;
    for (rep = 40; rep > 0; rep = rep - 1) {
        uint64_t i;
        for (i = 0; i < SORT_N; i = i + 1) {
            x = x * 1103515245ULL + 1;
            sort_a[i] = x >> 16;
        }
        for (i = 1; i < SORT_N; i = i + 1) {
            uint64_t key = sort_a[i];
            uint64_t j = i;
            while (j > 0 && key < sort_a[j - 1]) {
                sort_a[j] = sort_a[j - 1];
                j = j - 1;
            }
            sort_a[j] = key;
        }
    }
    return sort_a[500];
}
