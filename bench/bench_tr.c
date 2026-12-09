/* Times bench/translated.pnk, sieve and hash translated to Pancake by hand, against the same in C (native.c), best of RUNS, in this
   thread's CPU time. Its memory and result block live in an instance the C API lays out, inside the Pancake program's memory. The fuel
   used is printed, to compare with the VM's step count. Measurement only. Usage: bench_tr [RUNS] */
#define _DEFAULT_SOURCE /* glibc hides clock_gettime and CLOCK_THREAD_CPUTIME_ID under -std=c11 without it */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <pthread.h>
#include "nf_vm.h"

uint64_t native_sieve(void), native_hash(void);
extern void nf_tr_sieve(uint64_t m, uint64_t msz, uint64_t o);
extern void nf_tr_hash(uint64_t m, uint64_t msz, uint64_t o);

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
  int runs = argc > 1 ? atoi(argv[1]) : 3;
#ifdef __APPLE__
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
  setvbuf(stdout, NULL, _IONBF, 0);
  if (nf_init(16ULL << 20) != 0) return 2;
  const char *names[] = {"sieve", "hash"};
  void (*fns[])(uint64_t, uint64_t, uint64_t) = {nf_tr_sieve, nf_tr_hash};
  uint64_t (*nat[])(void) = {native_sieve, native_hash};
  printf("%-7s %12s %10s %10s %8s %s\n", "program", "fuel used", "Pancake s", "native s", "x native", "halt");
  for (int p = 0; p < 2; p++) {
    double best = 1e9, nbest = 1e9;
    uint64_t used = 0, hv = 0, st = 0, nv = 0;
    for (int r = 0; r < runs; r++) {
      nf_clear();
      nf_instance *in = nf_new(1, 65536, NULL, 0, 0, 0);
      uint64_t *o = nf_regs(in);
      o[0] = 100000000000ULL; o[1] = 0; o[2] = 0;
      double t0 = now();
      fns[p]((uint64_t)(uintptr_t)nf_mem(in), 65536, (uint64_t)(uintptr_t)o);
      double t1 = now();
      if (t1 - t0 < best) best = t1 - t0;
      used = 100000000000ULL - o[0]; st = o[1]; hv = o[2];
      t0 = now(); nv = nat[p](); t1 = now();
      if (t1 - t0 < nbest) nbest = t1 - t0;
    }
    printf("%-7s %12llu %10.3f %10.3f %8.1f %s\n", names[p], (unsigned long long)used, best, nbest, best / nbest,
           st == 1 && hv == nv ? "ok" : "MISMATCH");
  }
  return 0;
}
