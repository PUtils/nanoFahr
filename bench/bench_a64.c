/* Times the Arm64 code of nftr (with NFTR defined) or bench/ntl_a64.py for bench/programs against nf_run (vm_prep and vm_fast) and
   C (native.c), best of RUNS, in this thread's CPU time. Each run of the Arm64 code is checked against nf_run's whole final state: the status, the halt value, the pc, the
   fuel left, the registers and the memory. Then each program runs again from its start with less fuel than it needs, at several
   amounts, so that it stops out of fuel mid-run, and the two final states are compared again. Measurement only.
   Usage: bench_a64 DIR [RUNS] */
#define _DEFAULT_SOURCE /* glibc hides clock_gettime and CLOCK_THREAD_CPUTIME_ID under -std=c11 without it */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <pthread.h>
#include "nf_vm.h"
#include "nf_file.h"

uint64_t native_sieve(void), native_matmul(void), native_fib(void), native_hash(void), native_copy(void), native_hist(void),
    native_sort(void);
#ifdef NFTR
typedef nf_native_fn code_fn;
#define RUN(f, in) nf_run_native(in, f)
#else
typedef void code_fn(nf_state *);
#define RUN(f, in) (f)(nf_state_of(in))
#endif
code_fn a64_sieve, a64_matmul, a64_fib, a64_hash, a64_copy, a64_hist, a64_sort;
static const char *names[] = {"sieve", "matmul", "fib", "hash", "copy", "hist", "sort"};
static uint64_t (*natives[])(void) = {native_sieve, native_matmul, native_fib, native_hash, native_copy, native_hist, native_sort};
static code_fn *a64[] = {a64_sieve, a64_matmul, a64_fib, a64_hash, a64_copy, a64_hist, a64_sort};
#define NPROG (int)(sizeof names / sizeof names[0])

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}

static uint8_t *slurp(const char *path, uint64_t *len) {
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  fseek(f, 0, SEEK_END);
  long n = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t *b = malloc((size_t)n);
  if (fread(b, 1, (size_t)n, f) != (size_t)n) exit(2);
  fclose(f);
  *len = (uint64_t)n;
  return b;
}

static nf_instance *fresh(const uint8_t *file, const nf_image *im, uint64_t fuel) {
  nf_instance *in = nf_new(im->code_len, im->mem_size, NULL, 0, im->io_cap, im->modules);
  if (!in) { fprintf(stderr, "no room\n"); exit(2); }
  memcpy(nf_code(in), file + im->code_off, im->code_len * 8);
  memcpy(nf_mem(in), file + im->data_off, im->data_len);
  nf_state_of(in)->fuel = fuel;
  return in;
}

static int same(nf_instance *a, nf_instance *b, uint64_t msz) {
  return memcmp(nf_state_of(a), nf_state_of(b), sizeof(nf_state)) == 0 &&
         memcmp(nf_regs(a), nf_regs(b), NF_NUM_REGS * 8) == 0 && memcmp(nf_mem(a), nf_mem(b), msz) == 0;
}

#define FUEL 100000000000ULL

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: bench_a64 DIR [RUNS]\n"); return 2; }
  int runs = argc > 2 ? atoi(argv[2]) : 3;
  if (nf_init(64ULL << 20) != 0) return 2;
  setvbuf(stdout, NULL, _IONBF, 0);
#ifdef __APPLE__
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
  int bad = 0;
  printf("%-7s %12s %9s %9s %9s %8s %8s %s\n", "program", "steps", "vm_fast s", "arm64 s", "native s", "x fast", "x native",
         "check");
  for (int p = 0; p < NPROG; p++) {
    char path[4096];
    snprintf(path, sizeof path, "%s/%s.nfb", argv[1], names[p]);
    uint64_t len;
    uint8_t *file = slurp(path, &len);
    nf_limits lim = {~0ULL, 1ULL << 26, 1ULL << 16, 16, 1};
    nf_image im;
    if (nf_parse(file, len, &lim, &im) != NF_FILE_OK) { fprintf(stderr, "%s: refused\n", path); return 2; }
    double vbest = 1e9, abest = 1e9, nbest = 1e9;
    uint64_t steps = 0, nv = 0;
    int ok = 1;
    for (int r = 0; r < runs; r++) {
      nf_clear();
      nf_instance *v = fresh(file, &im, FUEL), *a = fresh(file, &im, FUEL);
      double t0 = now();
      nf_run(v);
      double t1 = now();
      RUN(a64[p], a);
      double t2 = now();
      nv = natives[p]();
      double t3 = now();
      if (t1 - t0 < vbest) vbest = t1 - t0;
      if (t2 - t1 < abest) abest = t2 - t1;
      if (t3 - t2 < nbest) nbest = t3 - t2;
      steps = FUEL - nf_state_of(v)->fuel;
      ok &= same(v, a, im.mem_size) && nf_state_of(a)->status == NF_HALTED && nf_state_of(a)->halt_code == nv;
    }
    /* Out of fuel at several points: the run must stop at the same instruction, in the same state. */
    uint64_t cuts[] = {0, 1, 2, 3, 7, 1000, 123457, steps / 3, steps / 2 + 1, steps - 1};
    for (unsigned c = 0; c < sizeof cuts / sizeof cuts[0]; c++) {
      nf_clear();
      nf_instance *v = fresh(file, &im, cuts[c]), *a = fresh(file, &im, cuts[c]);
      nf_run(v);
      RUN(a64[p], a);
      if (!same(v, a, im.mem_size) || nf_state_of(a)->status != NF_OUT_OF_FUEL) {
        ok = 0;
        fprintf(stderr, "%s: fuel %llu: pc %llu/%llu status %llu/%llu\n", names[p], (unsigned long long)cuts[c],
                (unsigned long long)nf_state_of(v)->pc, (unsigned long long)nf_state_of(a)->pc,
                (unsigned long long)nf_state_of(v)->status, (unsigned long long)nf_state_of(a)->status);
      }
    }
    printf("%-7s %12llu %9.4f %9.4f %9.4f %8.2f %8.2f %s\n", names[p], (unsigned long long)steps, vbest, abest, nbest,
           vbest / abest, abest / nbest, ok ? "ok" : "MISMATCH");
    bad |= !ok;
    free(file);
  }
  return bad;
}
