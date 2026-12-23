/* Runs backend B's MIPS64 code, as nftr-mips64 writes it, for each program of bench/a64, and for long, which run_mips64.sh writes,
   against vm.pnk's vm_run (nf_run_slow), from the program's start with every fuel from 0 to 59, and compares the whole final
   state: pc, fuel, status, halt value, registers, memory, and the host's calls. The MIPS64 code runs big-endian in Unicorn (QEMU's
   CPU), once as a 5Kc (MIPS64) and once as a MIPS64R2-generic, with its own control block, register block, memory and stack in the
   emulator's address space. It is called as n64 calls a function: the control block in a0, the step's address in a1, its own
   address in t9. Its call of the step's address is vm_step: the emulator stops there, the instance's state is copied to a native
   instance, nf_step runs one step of it, the state is copied back, and every register n64 lets a call change (at, v0, v1, a0 to
   a7, t0 to t3, t8, t9, hi, lo) is overwritten before the code goes on at ra. The control block and the register block are 64-bit
   words, which the machine reads most significant byte first: they are written and read that way, whatever this program's own
   byte order. The VM's memory is bytes and is copied as is.
   Usage: check_mips64 DIR, where DIR holds t_NAME.nfb and t_NAME.S for each. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unicorn/unicorn.h>
#include "nf_vm.h"
#include "nf_file.h"

static const char *names[] = {"mem", "div", "jrbad", "jrmid", "end", "loop", "host", "sel", "long"};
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
  snprintf(label, sizeof label, "mips64_t_%s:", name);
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

/* Words as the machine holds them, most significant byte first. */
static void be64_out(uint8_t *p, const uint64_t *w, size_t n) {
  for (size_t i = 0; i < n; i++) for (int b = 0; b < 8; b++) p[8 * i + b] = (uint8_t)(w[i] >> (56 - 8 * b));
}

static void be64_in(uint64_t *w, const uint8_t *p, size_t n) {
  for (size_t i = 0; i < n; i++) { w[i] = 0; for (int b = 0; b < 8; b++) w[i] = (w[i] << 8) | p[8 * i + b]; }
}

static void be32_out(uint8_t *p, const uint32_t *w, size_t n) {
  for (size_t i = 0; i < n; i++) for (int b = 0; b < 4; b++) p[4 * i + b] = (uint8_t)(w[i] >> (24 - 8 * b));
}

/* The emulator's state of the instance into in, or out of it. */
static void to_native(uc_engine *uc, nf_instance *in) {
  uint8_t b[NF_NUM_REGS * 8];
  ok(uc_mem_read(uc, CB, b, sizeof(nf_state)), "read cb");
  be64_in((uint64_t *)nf_state_of(in), b, sizeof(nf_state) / 8);
  ok(uc_mem_read(uc, REGB, b, NF_NUM_REGS * 8), "read regs");
  be64_in(nf_regs(in), b, NF_NUM_REGS);
  if (im.mem_size) ok(uc_mem_read(uc, MEMB, nf_mem(in), im.mem_size), "read mem");
}

static void from_native(uc_engine *uc, nf_instance *in) {
  uint8_t b[NF_NUM_REGS * 8];
  be64_out(b, (const uint64_t *)nf_state_of(in), sizeof(nf_state) / 8);
  ok(uc_mem_write(uc, CB, b, sizeof(nf_state)), "write cb");
  be64_out(b, nf_regs(in), NF_NUM_REGS);
  ok(uc_mem_write(uc, REGB, b, NF_NUM_REGS * 8), "write regs");
  if (im.mem_size) ok(uc_mem_write(uc, MEMB, nf_mem(in), im.mem_size), "write mem");
}

typedef struct { nf_instance *in; uint64_t steps; int wrong_k; } stepper;

/* Instructions of the function run, and which of its words ran. */
static uint64_t ran;
static uint8_t hit[1 << 20];

static void in_code(uc_engine *uc, uint64_t address, uint32_t size, void *user) {
  (void)uc; (void)size; (void)user;
  ran++;
  hit[(address - CODE) / 4] = 1;
}

/* The registers n64 lets a call change. */
static const int clobbered[] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25};
#define NCLOB (sizeof clobbered / sizeof clobbered[0])

/* The step's address: one step of the instance whose control block a0 points at, then back to ra. */
static void at_step(uc_engine *uc, uint64_t address, uint32_t size, void *user) {
  (void)size;
  if (address != STEP) return;
  stepper *s = user;
  uint64_t a0;
  uc_reg_read(uc, UC_MIPS_REG_4, &a0);
  if (a0 != CB) s->wrong_k = 1;
  to_native(uc, s->in);
  nf_step(s->in);
  from_native(uc, s->in);
  s->steps++;
  uint64_t junk = 0xDEADBEEFCAFEF00Dull ^ s->steps;
  for (unsigned i = 0; i < NCLOB; i++) uc_reg_write(uc, UC_MIPS_REG_0 + clobbered[i], &junk);
  uc_reg_write(uc, UC_MIPS_REG_HI, &junk);
  uc_reg_write(uc, UC_MIPS_REG_LO, &junk);
}

static const char *run_mips(int model, nf_instance *in, uint64_t *steps) {
  uc_engine *uc;
  ok(uc_open(UC_ARCH_MIPS, UC_MODE_MIPS64 | UC_MODE_BIG_ENDIAN, &uc), "open");
  ok(uc_ctl_set_cpu_model(uc, model), "cpu model");
  static uint8_t img[4 << 20];
  be32_out(img, code, code_n);
  ok(uc_mem_map(uc, CODE, up(code_n * 4), UC_PROT_READ | UC_PROT_EXEC), "map code");
  ok(uc_mem_write(uc, CODE, img, code_n * 4), "write code");
  ok(uc_mem_map(uc, CB, 0x1000, UC_PROT_READ | UC_PROT_WRITE), "map cb");
  ok(uc_mem_map(uc, REGB, 0x1000, UC_PROT_READ | UC_PROT_WRITE), "map regs");
  if (im.mem_size) ok(uc_mem_map(uc, MEMB, up(im.mem_size), UC_PROT_READ | UC_PROT_WRITE), "map mem");
  /* jr ra, with a nop in its delay slot, at the step's address and at the return address. */
  uint32_t jr_ra[2] = {0x03E00008u, 0};
  uint8_t jb[8];
  be32_out(jb, jr_ra, 2);
  ok(uc_mem_map(uc, STEP, 0x1000, UC_PROT_READ | UC_PROT_EXEC), "map step");
  ok(uc_mem_write(uc, STEP, jb, 8), "write step");
  ok(uc_mem_write(uc, RET, jb, 8), "write ret");
  ok(uc_mem_map(uc, STACK, STACK_LEN, UC_PROT_READ | UC_PROT_WRITE), "map stack");
  /* The control block: the state, then the register block, the memory and its size, as 64-bit words. */
  uint64_t cbw[7] = {0};
  memcpy(cbw, nf_state_of(in), sizeof(nf_state));
  cbw[4] = REGB; cbw[5] = MEMB; cbw[6] = im.mem_size;
  uint8_t cb[56];
  be64_out(cb, cbw, 7);
  ok(uc_mem_write(uc, CB, cb, sizeof cb), "write cb");
  from_native(uc, in);
  /* The caller's registers as n64 leaves them to a callee. */
  uint64_t a0 = CB, a1 = STEP, t9 = CODE, ra = RET, sp = STACK + STACK_LEN, gp = 0x9999999999999999ull;
  uc_reg_write(uc, UC_MIPS_REG_4, &a0); uc_reg_write(uc, UC_MIPS_REG_5, &a1); uc_reg_write(uc, UC_MIPS_REG_25, &t9);
  uc_reg_write(uc, UC_MIPS_REG_31, &ra); uc_reg_write(uc, UC_MIPS_REG_29, &sp); uc_reg_write(uc, UC_MIPS_REG_28, &gp);
  static const int kept[] = {16, 17, 18, 19, 20, 21, 22, 23, 30};
  uint64_t keep[9];
  for (int i = 0; i < 9; i++) {
    keep[i] = 0x1010101010101010ull * (uint64_t)(i + 1);
    uc_reg_write(uc, UC_MIPS_REG_0 + kept[i], &keep[i]);
  }
  stepper s = {in, 0, 0};
  uc_hook h;
  ok(uc_hook_add(uc, &h, UC_HOOK_CODE, at_step, &s, STEP, STEP), "hook");
  uc_hook h2;
  ok(uc_hook_add(uc, &h2, UC_HOOK_CODE, in_code, NULL, CODE, CODE + code_n * 4 - 1), "hook code");
  uc_err e = uc_emu_start(uc, CODE, RET, 0, 100000000);
  const char *why = NULL;
  uint64_t pc, sp2, gp2;
  uc_reg_read(uc, UC_MIPS_REG_PC, &pc); uc_reg_read(uc, UC_MIPS_REG_29, &sp2); uc_reg_read(uc, UC_MIPS_REG_28, &gp2);
  if (e != UC_ERR_OK) why = uc_strerror(e);
  else if (pc != RET) why = "did not return";
  else if (sp2 != sp || gp2 != gp) why = "sp or gp not kept";
  else if (s.wrong_k) why = "called the step with another control block";
  for (int i = 0; i < 9 && !why; i++) {
    uint64_t v;
    uc_reg_read(uc, UC_MIPS_REG_0 + kept[i], &v);
    if (v != keep[i]) why = "a callee-saved register not kept";
  }
  to_native(uc, in);
  *steps = s.steps;
  uc_close(uc);
  return why;
}

int main(int argc, char **argv) {
  if (argc < 2 || nf_init(16ULL << 20) != 0) return 2;
  struct { int model; const char *name; } cpus[] = {{UC_CPU_MIPS64_5KC, "5Kc (MIPS64)"},
                                                     {UC_CPU_MIPS64_MIPS64R2_GENERIC, "MIPS64R2-generic"}};
  for (unsigned c = 0; c < 2; c++) {
    printf("%s, big-endian\n", cpus[c].name);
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
        const char *why = run_mips(cpus[c].model, b, &steps);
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
      printf("  %-6s %zu words, %zu of them run; fuel 0 to 59: %llu MIPS instructions, %llu steps handed over; "
             "with enough, status %llu at pc %llu\n", names[p], code_n, used, (unsigned long long)ran, (unsigned long long)handed,
             (unsigned long long)last.status, (unsigned long long)last.pc);
      if (getenv("HITS")) for (size_t w = 0; w < code_n; w++) if (hit[w]) printf("hit %s %zu\n", names[p], w);
    }
  }
  printf(bad ? "FAIL\n" : "all agree\n");
  return bad;
}
