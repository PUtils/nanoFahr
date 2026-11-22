/* Times the HOL4 runtime on bench/programs, through the C API (hol/vm/rt/nf_vm.h): vm.pnk's vm_run as cake compiles it, best of RUNS,
   against the same workloads in C (native.c). The steps come from the fuel used. Measurement only: nothing here is proved.
   Usage: bench DIR [RUNS [PROGRAM]], where DIR holds sieve.nfb, matmul.nfb, fib.nfb and hash.nfb. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <pthread.h>
#include "nf_vm.h"
#include "nf_file.h"

/* With -DFAST, the run is fast.pnk's vm_prep and vm_fast, through an extra entry point, the table in a second instance's memory. */
#ifdef FAST
extern void nf_pk_fast(uint64_t k, uint64_t pt);
#endif

uint64_t native_sieve(void), native_matmul(void), native_fib(void), native_hash(void);
typedef uint64_t (*native_fn)(void);
static const char *names[] = {"sieve", "matmul", "fib", "hash"};
static native_fn natives[] = {native_sieve, native_matmul, native_fib, native_hash};

/* CPU time of this thread: other work on the machine moves wall-clock time a lot. */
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

#define FUEL 100000000000ULL

/* One run of vm_run from the file's initial state: seconds, steps and the halt value. */
static double run_once(const uint8_t *file, const nf_image *im, uint64_t *steps, uint64_t *hv, int *st) {
  nf_clear();
  nf_instance *in = nf_new(im->code_len, im->mem_size, NULL, 0, im->io_cap, im->modules);
  if (!in) { fprintf(stderr, "no room\n"); exit(2); }
  memcpy(nf_code(in), file + im->code_off, im->code_len * 8);
  memcpy(nf_mem(in), file + im->data_off, im->data_len);
  nf_state *s = nf_state_of(in);
  s->fuel = FUEL;
#ifdef FAST
  nf_instance *tab = nf_new(0, 16 * im->code_len + 8, NULL, 0, 0, 0);
  if (!tab) { fprintf(stderr, "no room\n"); exit(2); }
  uint64_t k = (uint64_t)(uintptr_t)s;
  double t0 = now();
  nf_pk_fast(k, (uint64_t)(uintptr_t)nf_mem(tab));
#else
  double t0 = now();
  if (nf_run(in) != NF_API_OK) { fprintf(stderr, "nf_run refused\n"); exit(2); }
#endif
  *st = (int)s->status;
  double t1 = now();
  *steps = FUEL - s->fuel;
  *hv = s->halt_code;
  return t1 - t0;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: bench DIR [RUNS]\n"); return 2; }
  int runs = argc > 2 ? atoi(argv[2]) : 3;
  if (nf_init(64ULL << 20) != 0) { fprintf(stderr, "nf_init failed\n"); return 2; }
  setvbuf(stdout, NULL, _IONBF, 0);
#ifdef __APPLE__
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
  printf("%-7s %12s %10s %8s %10s %8s %s\n", "program", "steps", "VM s", "ns/step", "native s", "x native", "halt");
  for (int p = 0; p < 4; p++) {
    if (argc > 3 && strcmp(argv[3], names[p]) != 0) continue;
    char path[4096];
    snprintf(path, sizeof path, "%s/%s.nfb", argv[1], names[p]);
    uint64_t len;
    uint8_t *file = slurp(path, &len);
    nf_limits lim = {~0ULL, 1ULL << 26, 1ULL << 16, 16, 1};
    nf_image im;
    if (nf_parse(file, len, &lim, &im) != NF_FILE_OK) { fprintf(stderr, "%s: refused\n", path); return 2; }
    double best = 1e9, nbest = 1e9;
    uint64_t steps = 0, hv = 0, nv = 0;
    int st = 0;
    for (int r = 0; r < runs; r++) {
      double t = run_once(file, &im, &steps, &hv, &st);
      if (t < best) best = t;
      double t0 = now();
      nv = natives[p]();
      double t1 = now();
      if (t1 - t0 < nbest) nbest = t1 - t0;
    }
    printf("%-7s %12llu %10.3f %8.2f %10.3f %8.0f %s\n", names[p], (unsigned long long)steps, best, best * 1e9 / steps, nbest,
           best / nbest, st == NF_HALTED && hv == nv ? "ok" : "MISMATCH");
    free(file);
  }
  return 0;
}
