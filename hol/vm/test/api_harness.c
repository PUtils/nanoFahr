/* Runs conformance vectors through the C API, rt/nf_vm.h: one instance per vector, run with nf_run, its final state printed in the
   format of harness_ffi.c, with the same test hosts. With --sys, or under a name containing "sys", it runs tests/system.py's lines
   through nf_sys_run instead, printing as sys_ffi.c does. Test code only. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_vm.h"

static uint64_t world;

static uint64_t word_host(void *ctx, uint32_t cap, uint64_t x, uint64_t y) {
  (void)ctx;
  uint64_t r = x + 3 * y + world + cap;
  world = world + 1;
  return r;
}

static uint64_t byte_host(void *ctx, uint32_t cap, uint64_t arg, const uint8_t *in, uint64_t in_len, uint8_t *out, uint64_t lim,
                          uint64_t *out_len) {
  (void)ctx;
  uint64_t r = arg + 3 * in_len + world + cap, n = in_len;
  world = world + 1;
  if (cap == 7) { *out_len = lim + 1; return r; }
  if (n > lim) n = lim;
  for (uint64_t i = 0; i < n; i++) out[i] = (uint8_t)(in[i] + 1);
  *out_len = n;
  return r;
}

/* One vector, "mem_size fuel mask modules code_hex", as an instance. NULL if the line is not one. */
static nf_instance *vector(char *s, char **rest, uint64_t *msz) {
  unsigned long long mem_size, fuel, mask, mods;
  int used;
  static char hex[1 << 26];
  if (sscanf(s, "%llu %llu %llu %llu %[0-9a-f-]%n", &mem_size, &fuel, &mask, &mods, hex, &used) != 5) return NULL;
  size_t n = strcmp(hex, "-") == 0 ? 0 : strlen(hex) / 2;
  uint32_t caps[64];
  uint64_t c = 0;
  for (int j = 0; j < 64; j++) if ((mask >> j) & 1) caps[c++] = (uint32_t)j;
  nf_instance *inst = nf_new(n / 8, mem_size, caps, c, 32, mods);
  if (inst == NULL) { fprintf(stderr, "api_harness: no room for a vector\n"); exit(2); }
  uint8_t *code = nf_code(inst);
  for (size_t i = 0; i < n; i++) { unsigned v; sscanf(hex + 2 * i, "%2x", &v); code[i] = (uint8_t)v; }
  nf_state_of(inst)->fuel = fuel;
  nf_set_host(inst, word_host, byte_host, NULL);
  *msz = mem_size;
  if (rest != NULL) *rest = s + used;
  return inst;
}

/* The world after the pc and fuel for one vector; for a system it comes once, after every instance. */
static void report(nf_instance *inst, uint64_t msz, int with_world) {
  nf_state *st = nf_state_of(inst);
  printf("%llu %llu %llu %llu", (unsigned long long)st->status,
         (unsigned long long)(st->status == NF_HALTED ? st->halt_code : 0), (unsigned long long)st->pc,
         (unsigned long long)st->fuel);
  if (with_world) printf(" %llu", (unsigned long long)world);
  for (int r = 0; r < NF_NUM_REGS; r++) printf(" %llu", (unsigned long long)nf_regs(inst)[r]);
  uint64_t hash = 0xcbf29ce484222325ULL;
  const uint8_t *m = nf_mem(inst);
  for (uint64_t j = 0; j < msz; j++) hash = (hash ^ m[j]) * 1099511628211ULL;
  printf(" %llu", (unsigned long long)hash);
}

int main(int argc, char **argv) {
  static char line[1 << 26];
  int sys = (argc > 1 && strcmp(argv[1], "--sys") == 0) || strstr(argv[0], "sys") != NULL;
  if (nf_init(1ULL << 30) != 0) { fprintf(stderr, "api_harness: nf_init failed\n"); return 2; }
  while (fgets(line, sizeof line, stdin)) {
    nf_clear();
    world = 0;
    if (!sys) {
      uint64_t msz;
      nf_instance *inst = vector(line, NULL, &msz);
      if (inst == NULL) { printf("bad line\n"); continue; }
      nf_run(inst);
      report(inst, msz, 1);
      printf("\n");
      continue;
    }
    /* "sched;vector;vector;...": the schedule's instance numbers, comma separated. */
    char *semi = strchr(line, ';');
    if (semi == NULL) { printf("bad line\n"); continue; }
    *semi = 0;
    static uint64_t sched[1 << 20];
    uint64_t len = 0;
    for (char *p = line; *p; ) {
      sched[len++] = strtoull(p, &p, 10);
      if (*p == ',') p++;
    }
    static nf_instance *insts[1024];
    static uint64_t msz[1024];
    uint64_t count = 0;
    for (char *p = semi + 1; *p && *p != '\n'; ) {
      char *rest;
      insts[count] = vector(p, &rest, &msz[count]);
      if (insts[count] == NULL) break;
      count++;
      p = rest;
      if (*p == ';') p++;
    }
    if (nf_sys_run(insts, count, sched, len) != NF_API_OK) { fprintf(stderr, "schedule names a missing instance\n"); exit(2); }
    for (uint64_t i = 0; i < count; i++) { report(insts[i], msz[i], 0); printf("\n"); }
    printf("%llu\n", (unsigned long long)world);
  }
  return 0;
}
