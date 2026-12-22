/* Runs backend T's Thumb code, as nftr-thumb writes it, for each program of bench/a64 against vm.pnk's vm_run (nf_run_slow), from the
   program's start with every fuel from 0 to 59, and compares the whole final state: pc, fuel, status, halt value, registers, memory,
   and the host's calls. The Thumb code runs in Unicorn (QEMU's CPU) as a Cortex-M0 (ARMv6-M), in thread mode, with its own control
   block, memory and stack in the emulator's address space, and is called as thumb_call_correct says: by AAPCS, with the control
   block in r0. It runs the VM while it can and returns; the operations it leaves (a stop, a host call, a float) are then one step of
   the VM, nf_step on a native instance holding the same state, and the code is called again, until the VM stops. After each call the
   code must have returned to lr with sp, lr and r4 to r11 as they were, and written nothing outside the control block's first 16
   bytes, its register file, the instance's memory and the 36 bytes below the stack pointer.
   Usage: check_thumb DIR, where DIR holds t_NAME.nfb and t_NAME.bin for each. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unicorn/unicorn.h>
#include "nf_vm.h"
#include "nf_file.h"

static const char *names[] = {"mem", "div", "jrbad", "jrmid", "end", "loop", "host", "sel"};
#define N (sizeof names / sizeof names[0])

/* The emulator's memory: the code, the control block (with the register file at 40), the program's memory, the return address and
   the stack. */
#define CODE 0x00010000u
#define CB 0x00100000u
#define CB_LEN 0x1000u
#define MEMB 0x00200000u
#define RET 0x01000100u
#define STACK 0x01100000u
#define STACK_LEN 0x10000u

static int bad;
static uint8_t file[1 << 16];
static nf_image im;
static uint8_t code[1 << 22];
static size_t code_n;

typedef struct { uint64_t n, seen[64]; } calls;
static void note(calls *c, uint64_t v) { if (c->n < 64) c->seen[c->n++] = v; }

static uint64_t host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1) {
  calls *c = ctx;
  note(c, cap); note(c, a0); note(c, a1);
  return 8 * a0 + 1;
}

static uint64_t host_io(void *ctx, uint32_t cap, uint64_t arg, const uint8_t *in, uint64_t in_len, uint8_t *out, uint64_t out_limit,
                        uint64_t *out_len) {
  calls *c = ctx;
  note(c, cap); note(c, arg); note(c, in_len); note(c, out_limit);
  for (uint64_t i = 0; i < in_len; i++) note(c, in[i]);
  for (uint64_t i = 0; i < 8 && i < out_limit; i++) out[i] = (uint8_t)(i + 1);
  *out_len = 8;
  return 5;
}

static void load(const char *dir, const char *name) {
  char path[4096];
  snprintf(path, sizeof path, "%s/t_%s.nfb", dir, name);
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  size_t len = fread(file, 1, sizeof file, f);
  fclose(f);
  nf_limits lim = {~0ULL, 1ULL << 26, 1ULL << 16, 16, 1};
  if (nf_parse(file, len, &lim, &im) != NF_FILE_OK) { fprintf(stderr, "%s: refused\n", path); exit(2); }
  snprintf(path, sizeof path, "%s/t_%s.bin", dir, name);
  f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  code_n = fread(code, 1, sizeof code, f);
  fclose(f);
  if (code_n == 0 || code_n == sizeof code || code_n % 2) { fprintf(stderr, "%s: no code\n", path); exit(2); }
}

static nf_instance *make(uint64_t fuel, calls *c) {
  static const uint32_t caps[] = {0, 1};
  nf_instance *in = nf_new(im.code_len, im.mem_size, caps, 2, im.io_cap, im.modules);
  if (!in) { fprintf(stderr, "no room\n"); exit(2); }
  memcpy(nf_code(in), file + im.code_off, im.code_len * 8);
  memcpy(nf_mem(in), file + im.data_off, im.data_len);
  nf_state_of(in)->fuel = fuel;
  nf_set_host(in, host, host_io, c);
  return in;
}

static uint32_t up(uint64_t n) { return (uint32_t)((n + 0xFFF) & ~0xFFFull); }

static void ok(uc_err e, const char *what) {
  if (e != UC_ERR_OK) { fprintf(stderr, "unicorn: %s: %s\n", what, uc_strerror(e)); exit(2); }
}

/* The control block's pc and fuel, register file and the instance's memory, into the native instance or out of it. */
static void to_native(uc_engine *uc, nf_instance *in) {
  uint64_t pf[2];
  ok(uc_mem_read(uc, CB, pf, 16), "read cb");
  nf_state_of(in)->pc = pf[0];
  nf_state_of(in)->fuel = pf[1];
  ok(uc_mem_read(uc, CB + 40, nf_regs(in), NF_NUM_REGS * 8), "read regs");
  if (im.mem_size) ok(uc_mem_read(uc, MEMB, nf_mem(in), im.mem_size), "read mem");
}

static void from_native(uc_engine *uc, nf_instance *in) {
  uint64_t pf[2] = {nf_state_of(in)->pc, nf_state_of(in)->fuel};
  ok(uc_mem_write(uc, CB, pf, 16), "write cb");
  ok(uc_mem_write(uc, CB + 40, nf_regs(in), NF_NUM_REGS * 8), "write regs");
  if (im.mem_size) ok(uc_mem_write(uc, MEMB, nf_mem(in), im.mem_size), "write mem");
}

/* Instructions of the code run, and the halfwords reached. */
static uint64_t ran;
static uint8_t hit[1 << 21];

static void in_code(uc_engine *uc, uint64_t address, uint32_t size, void *user) {
  (void)uc; (void)size; (void)user;
  ran++;
  hit[(address - CODE) / 2] = 1;
}

/* The memory outside what a call may write, saved before it to compare after. */
static uint8_t cb_before[CB_LEN], cb_after[CB_LEN], st_before[STACK_LEN], st_after[STACK_LEN];

static const char *call(uc_engine *uc) {
  uint32_t r0 = CB, lr = RET | 1, sp = STACK + STACK_LEN - 64;
  uint32_t keep[8];
  int kept[] = {UC_ARM_REG_R4, UC_ARM_REG_R5, UC_ARM_REG_R6, UC_ARM_REG_R7,
                UC_ARM_REG_R8, UC_ARM_REG_R9, UC_ARM_REG_R10, UC_ARM_REG_R11};
  for (int i = 0; i < 8; i++) { keep[i] = 0x10101010u * (uint32_t)(i + 1) + 3; uc_reg_write(uc, kept[i], &keep[i]); }
  uc_reg_write(uc, UC_ARM_REG_R0, &r0);
  uc_reg_write(uc, UC_ARM_REG_LR, &lr);
  uc_reg_write(uc, UC_ARM_REG_SP, &sp);
  ok(uc_mem_read(uc, CB, cb_before, CB_LEN), "read cb");
  ok(uc_mem_read(uc, STACK, st_before, STACK_LEN), "read stack");
  uc_err e = uc_emu_start(uc, CODE | 1, RET, 0, 100000000);
  if (e != UC_ERR_OK) return uc_strerror(e);
  uint32_t pc, sp2, lr2;
  uc_reg_read(uc, UC_ARM_REG_PC, &pc); uc_reg_read(uc, UC_ARM_REG_SP, &sp2); uc_reg_read(uc, UC_ARM_REG_LR, &lr2);
  if (pc != RET) return "did not return";
  if (sp2 != sp) return "sp not kept";
  if (lr2 != lr) return "lr not kept";
  for (int i = 0; i < 8; i++) { uint32_t v; uc_reg_read(uc, kept[i], &v); if (v != keep[i]) return "a callee-saved register not kept"; }
  ok(uc_mem_read(uc, CB, cb_after, CB_LEN), "read cb");
  ok(uc_mem_read(uc, STACK, st_after, STACK_LEN), "read stack");
  if (memcmp(cb_before + 16, cb_after + 16, 24) != 0 || memcmp(cb_before + 40 + 128, cb_after + 40 + 128, CB_LEN - 168) != 0)
    return "wrote the control block outside pc, fuel and the register file";
  if (memcmp(st_before, st_after, sp - 36 - STACK) != 0 || memcmp(st_before + (sp - STACK), st_after + (sp - STACK), STACK + STACK_LEN - sp) != 0)
    return "wrote the stack outside the 36 bytes below sp";
  return NULL;
}

static const char *run_thumb(nf_instance *in, uint64_t *calls_n, uint64_t *steps) {
  uc_engine *uc;
  ok(uc_open(UC_ARCH_ARM, UC_MODE_THUMB | UC_MODE_MCLASS, &uc), "open");
  ok(uc_ctl_set_cpu_model(uc, UC_CPU_ARM_CORTEX_M0), "cpu model");
  /* The code and 512 bytes after it, read-only, as img_ok has them apart from everything else. */
  ok(uc_mem_map(uc, CODE, up(code_n + 512), UC_PROT_READ | UC_PROT_EXEC), "map code");
  ok(uc_mem_write(uc, CODE, code, code_n), "write code");
  ok(uc_mem_map(uc, CB, CB_LEN, UC_PROT_READ | UC_PROT_WRITE), "map cb");
  if (im.mem_size) ok(uc_mem_map(uc, MEMB, up(im.mem_size), UC_PROT_READ | UC_PROT_WRITE), "map mem");
  ok(uc_mem_map(uc, RET & ~0xFFFu, 0x1000, UC_PROT_READ | UC_PROT_EXEC), "map ret");
  ok(uc_mem_map(uc, STACK, STACK_LEN, UC_PROT_READ | UC_PROT_WRITE), "map stack");
  /* The control block: pc and fuel, then 16 bytes the code leaves, the memory's base and size as 32-bit words, the register file. */
  uint8_t cb[CB_LEN];
  for (unsigned i = 0; i < CB_LEN; i++) cb[i] = (uint8_t)(0xA5 ^ i);
  uint32_t memb = MEMB, size = (uint32_t)im.mem_size;
  memcpy(cb + 32, &memb, 4); memcpy(cb + 36, &size, 4);
  ok(uc_mem_write(uc, CB, cb, CB_LEN), "write cb");
  from_native(uc, in);
  uc_hook h;
  ok(uc_hook_add(uc, &h, UC_HOOK_CODE, in_code, NULL, CODE, CODE + code_n - 1), "hook code");
  const char *why = NULL;
  *calls_n = *steps = 0;
  while (nf_state_of(in)->status == NF_RUNNING) {
    if (*calls_n > 1000) { why = "too many calls"; break; }
    why = call(uc);
    ++*calls_n;
    if (why) break;
    to_native(uc, in);
    if (nf_state_of(in)->status != NF_RUNNING) break;
    nf_step(in);
    ++*steps;
    from_native(uc, in);
  }
  uc_close(uc);
  return why;
}

int main(int argc, char **argv) {
  if (argc < 2 || nf_init(16ULL << 20) != 0) return 2;
  printf("Cortex-M0 (ARMv6-M)\n");
  for (unsigned p = 0; p < N; p++) {
    load(argv[1], names[p]);
    nf_state last = {0};
    uint64_t handed = 0, entered = 0;
    ran = 0;
    memset(hit, 0, sizeof hit);
    for (uint64_t fuel = 0; fuel < 60; fuel++) {
      nf_clear();
      static calls k[2];
      memset(k, 0, sizeof k);
      nf_instance *a = make(fuel, &k[0]), *b = make(fuel, &k[1]);
      nf_run_slow(a);
      uint64_t n, steps;
      const char *why = run_thumb(b, &n, &steps);
      handed += steps;
      entered += n;
      if (why) { bad = 1; printf("  %s: fuel %llu: %s\n", names[p], (unsigned long long)fuel, why); continue; }
      if (memcmp(nf_state_of(a), nf_state_of(b), sizeof(nf_state)) != 0 || memcmp(nf_regs(a), nf_regs(b), NF_NUM_REGS * 8) != 0 ||
          memcmp(nf_mem(a), nf_mem(b), im.mem_size) != 0 || k[0].n != k[1].n || memcmp(k[0].seen, k[1].seen, sizeof k[0].seen) != 0) {
        bad = 1;
        printf("  %s: fuel %llu: MISMATCH\n", names[p], (unsigned long long)fuel);
      }
      last = *nf_state_of(a);
    }
    size_t used = 0;
    for (size_t w = 0; w < code_n / 2; w++) used += hit[w];
    printf("  %-6s %zu halfwords, %zu of them run; fuel 0 to 59: %llu Thumb instructions, %llu calls, %llu steps left to the VM; "
           "with enough, status %llu at pc %llu\n", names[p], code_n / 2, used, (unsigned long long)ran, (unsigned long long)entered,
           (unsigned long long)handed, (unsigned long long)last.status, (unsigned long long)last.pc);
  }
  printf(bad ? "FAIL\n" : "all agree\n");
  return bad;
}
