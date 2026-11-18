/* What rt/nf_vm.h promises beyond the machine: each rule, and each error, shown happening. Test code only. */
#include <stdio.h>
#include <string.h>
#include "nf_vm.h"

static int failures;
static nf_instance *other;
static int inner;

static void expect(const char *name, long long got, long long want) {
  if (got != want) { printf("FAIL %s: got %lld, want %lld\n", name, got, want); failures++; }
}

static void put(uint8_t *code, int i, uint8_t op, uint8_t a, uint8_t b, uint32_t imm) {
  uint8_t *c = code + i * NF_INSTR_BYTES;
  c[0] = op; c[1] = a; c[2] = b; c[3] = 0;
  c[4] = (uint8_t)imm; c[5] = (uint8_t)(imm >> 8); c[6] = (uint8_t)(imm >> 16); c[7] = (uint8_t)(imm >> 24);
}

/* A host that tries to use the API from inside a call. */
static uint64_t reentrant(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1) {
  (void)ctx; (void)cap; (void)a0; (void)a1;
  inner = nf_step(other);
  return 42;
}

int main(void) {
  uint32_t cap0 = 0;
  expect("nf_new before nf_init", nf_new(1, 8, NULL, 0, 0, 0) == NULL, 1);
  expect("nf_step before nf_init", nf_step(NULL), NF_API_BUSY);
  expect("nf_init", nf_init(4 << 20), 0);
  expect("nf_init twice", nf_init(4 << 20), 1);

  /* A word call through a granted capability: host 0 answers into r0, then halt with r0. */
  nf_instance *a = nf_new(2, 64, &cap0, 1, 16, 0);
  other = nf_new(2, 64, NULL, 0, 0, 0);
  expect("two instances", a != NULL && other != NULL, 1);
  put(nf_code(a), 0, 64, 0, 0, 0);
  put(nf_code(a), 1, 1, 0, 0, 0);
  nf_state_of(a)->fuel = 10;
  nf_set_host(a, reentrant, NULL, NULL);
  expect("nf_run", nf_run(a), NF_API_OK);
  expect("halted", (long long)nf_state_of(a)->status, NF_HALTED);
  expect("the host's answer reaches r0", (long long)nf_regs(a)[0], 42);
  expect("a host calling the API is refused", inner, NF_API_BUSY);
  expect("and the other instance did not move", (long long)nf_state_of(other)->fuel, 0);
  expect("its status is still running", (long long)nf_state_of(other)->status, NF_RUNNING);

  /* Without a host, a granted call answers 0. */
  nf_instance *b = nf_new(2, 8, &cap0, 1, 0, 0);
  put(nf_code(b), 0, 64, 0, 0, 0);
  put(nf_code(b), 1, 1, 0, 0, 0);
  nf_regs(b)[0] = 7;
  nf_state_of(b)->fuel = 10;
  nf_run(b);
  expect("no host answers 0", (long long)nf_regs(b)[0], 0);

  /* A schedule naming no instance stops there, the steps before it done. */
  nf_state_of(other)->fuel = 10;
  nf_instance *both[2] = {a, other};
  uint64_t sched[3] = {1, 2, 1};
  expect("missing instance", nf_sys_run(both, 2, sched, 3), NF_API_NO_INSTANCE);
  expect("the step before it was done", (long long)nf_state_of(other)->fuel, 9);

  /* Too big, then room again after nf_clear. */
  expect("no room", nf_new(1, 8 << 20, NULL, 0, 0, 0) == NULL, 1);
  uint64_t big[1] = {0};
  int filled = 0;
  while (nf_new(1, 256 << 10, NULL, 0, 0, 0) != NULL) filled++;
  expect("memory fills", filled > 0, 1);
  expect("nf_sys_run with no room for the schedule", nf_sys_run(both, 2, big, 1 << 20), NF_API_NO_ROOM);
  nf_clear();
  nf_instance *c = nf_new(1, 256 << 10, NULL, 0, 0, 0);
  expect("room after nf_clear", c != NULL, 1);
  expect("new memory is zero", c != NULL && nf_mem(c)[100] == 0 && nf_state_of(c)->pc == 0, 1);
  expect("io limit too large", nf_new(1, 8, NULL, 0, 1ULL << 32, 0) == NULL, 1);

  if (failures == 0) printf("PASS api: every rule of nf_vm.h shown\n");
  return failures != 0;
}
