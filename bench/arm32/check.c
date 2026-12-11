/* Runs backend B's 32-bit ARM code, as nftr-arm32 writes it, for each program of bench/a64 against vm.pnk's vm_run (nf_run_slow), from
   the program's start with every fuel from 0 to 59, and compares the whole final state: pc, fuel, status, halt value, registers,
   memory, and the host's calls. The ARM code runs in Unicorn (QEMU's CPU), once as an ARM1176 (ARMv6K) and once as a Cortex-A15
   (ARMv7-A), in user mode, with its own control block, register block, memory and stack in the emulator's 32-bit address space. Its
   call of the step's address is vm_step: the emulator stops there, the instance's state is copied to a native instance, nf_step runs
   one step of it, the state is copied back, r0 to r3 and r12 are overwritten as a call may, and the code goes on at lr.
   Usage: check_arm32 DIR, where DIR holds t_NAME.nfb and t_NAME.S for each. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unicorn/unicorn.h>
#include "nf_vm.h"
#include "nf_file.h"

static const char *names[] = {"mem", "div", "jrbad", "jrmid", "end", "loop", "host", "sel"};
#define N (sizeof names / sizeof names[0])

/* The emulator's memory: the code, the control block, the register block, the program's memory, the step's address, the return
   address and the stack. */
#define CODE 0x00010000u
#define CB 0x00100000u
#define REGB 0x00101000u
#define MEMB 0x00200000u
#define STEP 0x01000000u
#define RET 0x01000100u
#define STACK 0x01100000u
#define STACK_LEN 0x10000u

static int bad;
static uint8_t file[1 << 16];
static nf_image im;
static uint32_t code[1 << 20];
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
  /* The function's words: the .long lines after its label. */
  snprintf(path, sizeof path, "%s/t_%s.S", dir, name);
  f = fopen(path, "r");
  if (!f) { perror(path); exit(2); }
  char line[256], label[64];
  snprintf(label, sizeof label, "arm32_t_%s:", name);
  int in = 0;
  code_n = 0;
  while (fgets(line, sizeof line, f)) {
    if (strncmp(line, label, strlen(label)) == 0) { in = 1; continue; }
    unsigned long w;
    if (in && sscanf(line, " .long %lu", &w) == 1) {
      if (code_n == sizeof code / sizeof code[0]) { fprintf(stderr, "%s: too long\n", path); exit(2); }
      code[code_n++] = (uint32_t)w;
    }
  }
  fclose(f);
  if (code_n == 0) { fprintf(stderr, "%s: no function\n", path); exit(2); }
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

/* The emulator's state of the instance into in, or out of it. */
static void to_native(uc_engine *uc, nf_instance *in) {
  ok(uc_mem_read(uc, CB, nf_state_of(in), sizeof(nf_state)), "read cb");
  ok(uc_mem_read(uc, REGB, nf_regs(in), NF_NUM_REGS * 8), "read regs");
  if (im.mem_size) ok(uc_mem_read(uc, MEMB, nf_mem(in), im.mem_size), "read mem");
}

static void from_native(uc_engine *uc, nf_instance *in) {
  ok(uc_mem_write(uc, CB, nf_state_of(in), sizeof(nf_state)), "write cb");
  ok(uc_mem_write(uc, REGB, nf_regs(in), NF_NUM_REGS * 8), "write regs");
  if (im.mem_size) ok(uc_mem_write(uc, MEMB, nf_mem(in), im.mem_size), "write mem");
}

typedef struct { nf_instance *in; uint64_t steps; int wrong_k; } stepper;

/* Instructions of the function run, and the furthest position reached in its code, in words. */
static uint64_t ran;
static uint8_t hit[1 << 20];

static void in_code(uc_engine *uc, uint64_t address, uint32_t size, void *user) {
  (void)uc; (void)size; (void)user;
  ran++;
  hit[(address - CODE) / 4] = 1;
}

/* The step's address: one step of the instance whose control block r0 points at, then back to lr. */
static void at_step(uc_engine *uc, uint64_t address, uint32_t size, void *user) {
  (void)size;
  if (address != STEP) return;
  stepper *s = user;
  uint32_t r0;
  uc_reg_read(uc, UC_ARM_REG_R0, &r0);
  if (r0 != CB) s->wrong_k = 1;
  to_native(uc, s->in);
  nf_step(s->in);
  from_native(uc, s->in);
  s->steps++;
  uint32_t junk = 0xDEADBEEFu ^ (uint32_t)s->steps;
  int scratch[] = {UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_R2, UC_ARM_REG_R3, UC_ARM_REG_R12};
  for (unsigned i = 0; i < sizeof scratch / sizeof scratch[0]; i++) uc_reg_write(uc, scratch[i], &junk);
}

static const char *run_arm(int model, nf_instance *in, uint64_t *steps) {
  uc_engine *uc;
  ok(uc_open(UC_ARCH_ARM, UC_MODE_ARM, &uc), "open");
  ok(uc_ctl_set_cpu_model(uc, model), "cpu model");
  ok(uc_mem_map(uc, CODE, up(code_n * 4), UC_PROT_READ | UC_PROT_EXEC), "map code");
  ok(uc_mem_write(uc, CODE, code, code_n * 4), "write code");
  ok(uc_mem_map(uc, CB, 0x1000, UC_PROT_READ | UC_PROT_WRITE), "map cb");
  ok(uc_mem_map(uc, REGB, 0x1000, UC_PROT_READ | UC_PROT_WRITE), "map regs");
  if (im.mem_size) ok(uc_mem_map(uc, MEMB, up(im.mem_size), UC_PROT_READ | UC_PROT_WRITE), "map mem");
  ok(uc_mem_map(uc, STEP, 0x1000, UC_PROT_READ | UC_PROT_EXEC), "map step");
  uint32_t bxlr[2] = {0xE12FFF1Eu, 0xE12FFF1Eu};
  ok(uc_mem_write(uc, STEP, bxlr, 4), "write step");
  ok(uc_mem_write(uc, RET, bxlr + 1, 4), "write ret");
  ok(uc_mem_map(uc, STACK, STACK_LEN, UC_PROT_READ | UC_PROT_WRITE), "map stack");
  /* The control block: the state, then the register block, the memory and its size, as 64-bit words. */
  uint8_t cb[64] = {0};
  memcpy(cb, nf_state_of(in), sizeof(nf_state));
  uint64_t regb = REGB, memb = MEMB, size = im.mem_size;
  memcpy(cb + 32, &regb, 8); memcpy(cb + 40, &memb, 8); memcpy(cb + 48, &size, 8);
  ok(uc_mem_write(uc, CB, cb, sizeof cb), "write cb");
  ok(uc_mem_write(uc, REGB, nf_regs(in), NF_NUM_REGS * 8), "write regs");
  if (im.mem_size) ok(uc_mem_write(uc, MEMB, nf_mem(in), im.mem_size), "write mem");
  /* User mode, ARM state; the caller's registers as AAPCS leaves them to a callee. */
  uint32_t cpsr = 0x10, r0 = CB, r1 = STEP, lr = RET, sp = STACK + STACK_LEN, r9 = 0x99999999u;
  ok(uc_reg_write(uc, UC_ARM_REG_CPSR, &cpsr), "cpsr");
  uc_reg_write(uc, UC_ARM_REG_R0, &r0); uc_reg_write(uc, UC_ARM_REG_R1, &r1);
  uc_reg_write(uc, UC_ARM_REG_LR, &lr); uc_reg_write(uc, UC_ARM_REG_SP, &sp); uc_reg_write(uc, UC_ARM_REG_R9, &r9);
  uint32_t keep[8];
  int kept[] = {UC_ARM_REG_R4, UC_ARM_REG_R5, UC_ARM_REG_R6, UC_ARM_REG_R7, UC_ARM_REG_R8, UC_ARM_REG_R10, UC_ARM_REG_R11};
  for (int i = 0; i < 7; i++) { keep[i] = 0x10101010u * (uint32_t)(i + 1); uc_reg_write(uc, kept[i], &keep[i]); }
  stepper s = {in, 0, 0};
  uc_hook h;
  ok(uc_hook_add(uc, &h, UC_HOOK_CODE, at_step, &s, STEP, STEP), "hook");
  uc_hook h2;
  ok(uc_hook_add(uc, &h2, UC_HOOK_CODE, in_code, NULL, CODE, CODE + code_n * 4 - 1), "hook code");
  uc_err e = uc_emu_start(uc, CODE, RET, 0, 100000000);
  const char *why = NULL;
  uint32_t pc, sp2, r9b;
  uc_reg_read(uc, UC_ARM_REG_PC, &pc); uc_reg_read(uc, UC_ARM_REG_SP, &sp2); uc_reg_read(uc, UC_ARM_REG_R9, &r9b);
  if (e != UC_ERR_OK) why = uc_strerror(e);
  else if (pc != RET) why = "did not return";
  else if (sp2 != sp || r9b != r9) why = "sp or r9 not kept";
  else if (s.wrong_k) why = "called the step with another control block";
  for (int i = 0; i < 7 && !why; i++) { uint32_t v; uc_reg_read(uc, kept[i], &v); if (v != keep[i]) why = "a callee-saved register not kept"; }
  to_native(uc, in);
  *steps = s.steps;
  uc_close(uc);
  return why;
}

int main(int argc, char **argv) {
  if (argc < 2 || nf_init(16ULL << 20) != 0) return 2;
  struct { int model; const char *name; } cpus[] = {{UC_CPU_ARM_1176, "ARM1176 (ARMv6K)"}, {UC_CPU_ARM_CORTEX_A15, "Cortex-A15 (ARMv7-A)"}};
  for (unsigned c = 0; c < 2; c++) {
    printf("%s\n", cpus[c].name);
    for (unsigned p = 0; p < N; p++) {
      load(argv[1], names[p]);
      nf_state last = {0};
      uint64_t handed = 0;
      ran = 0;
      memset(hit, 0, sizeof hit);
      for (uint64_t fuel = 0; fuel < 60; fuel++) {
        nf_clear();
        static calls k[2];
        memset(k, 0, sizeof k);
        nf_instance *a = make(fuel, &k[0]), *b = make(fuel, &k[1]);
        nf_run_slow(a);
        uint64_t steps;
        const char *why = run_arm(cpus[c].model, b, &steps);
        handed += steps;
        if (why) { bad = 1; printf("  %s: fuel %llu: %s\n", names[p], (unsigned long long)fuel, why); continue; }
        if (memcmp(nf_state_of(a), nf_state_of(b), sizeof(nf_state)) != 0 || memcmp(nf_regs(a), nf_regs(b), NF_NUM_REGS * 8) != 0 ||
            memcmp(nf_mem(a), nf_mem(b), im.mem_size) != 0 || k[0].n != k[1].n || memcmp(k[0].seen, k[1].seen, sizeof k[0].seen) != 0) {
          bad = 1;
          printf("  %s: fuel %llu: MISMATCH\n", names[p], (unsigned long long)fuel);
        }
        last = *nf_state_of(a);
      }
      size_t used = 0;
      for (size_t w = 0; w < code_n; w++) used += hit[w];
      printf("  %-6s %zu words, %zu of them run; fuel 0 to 59: %llu ARM instructions, %llu steps handed over; with enough, status %llu "
             "at pc %llu\n", names[p], code_n, used, (unsigned long long)ran, (unsigned long long)handed, (unsigned long long)last.status,
             (unsigned long long)last.pc);
      if (getenv("HITS")) for (size_t w = 0; w < code_n; w++) if (hit[w]) printf("hit %s %zu\n", names[p], w);
    }
  }
  printf(bad ? "FAIL\n" : "all agree\n");
  return bad;
}
