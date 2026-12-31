/* Runs backend RV32's code, as nftr-rv32 writes it, for the programs of bench/rv32 it takes and for bench/a64's sel against
   vm.pnk's vm_run (nf_run_slow), from the program's start with every fuel from 0 to 59, and compares the whole final state: pc,
   fuel, status, the halt value when the status is halted, registers and memory. The code runs in Unicorn (QEMU's CPU), once as a
   generic RV32 and once as a SiFive E31 (RV32IMAC), with its own control block, register block, memory and stack in the emulator's
   32-bit address space. It is called as ILP32 calls a function, with the control block in a0, and must return to ra with sp, gp,
   tp, ra and s0 to s11 as they were. RV32 hands nothing over: the code is the whole VM, so nothing stops it between its start and
   its return.
   Usage: check_rv32 DIR NAME..., where DIR holds t_NAME.nfb and t_NAME.S for each NAME. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unicorn/unicorn.h>
#include "nf_vm.h"
#include "nf_file.h"

/* The emulator's memory: the code, the control block, the register block, the program's memory, the return address and the
   stack. */
#define CODE 0x00010000u
#define CB 0x00100000u
#define REGB 0x00101000u
#define MEMB 0x00200000u
#define RET 0x01000100u
#define STACK 0x01100000u
#define STACK_LEN 0x10000u

static int bad;
static uint8_t file[1 << 16];
static nf_image im;
static uint32_t code[1 << 20];
static size_t code_n;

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
  snprintf(label, sizeof label, "rv32_t_%s:", name);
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

static nf_instance *make(uint64_t fuel) {
  nf_instance *in = nf_new(im.code_len, im.mem_size, NULL, 0, im.io_cap, im.modules);
  if (!in) { fprintf(stderr, "no room\n"); exit(2); }
  memcpy(nf_code(in), file + im.code_off, im.code_len * 8);
  memcpy(nf_mem(in), file + im.data_off, im.data_len);
  nf_state_of(in)->fuel = fuel;
  return in;
}

static uint32_t up(uint64_t n) { return (uint32_t)((n + 0xFFF) & ~0xFFFull); }

static void ok(uc_err e, const char *what) {
  if (e != UC_ERR_OK) { fprintf(stderr, "unicorn: %s: %s\n", what, uc_strerror(e)); exit(2); }
}

/* Instructions of the function run, and which of its words ran. */
static uint64_t ran;
static uint8_t hit[1 << 20];

static void in_code(uc_engine *uc, uint64_t address, uint32_t size, void *user) {
  (void)uc; (void)size; (void)user;
  ran++;
  hit[(address - CODE) / 4] = 1;
}

/* The control block, the register block and the memory, little-endian as RV32 is: the 64-bit words are copied as they are. */
static const char *run_rv32(int model, nf_instance *in) {
  uc_engine *uc;
  ok(uc_open(UC_ARCH_RISCV, UC_MODE_RISCV32, &uc), "open");
  ok(uc_ctl_set_cpu_model(uc, model), "cpu model");
  ok(uc_mem_map(uc, CODE, up(code_n * 4), UC_PROT_READ | UC_PROT_EXEC), "map code");
  ok(uc_mem_write(uc, CODE, code, code_n * 4), "write code");
  ok(uc_mem_map(uc, CB, 0x1000, UC_PROT_READ | UC_PROT_WRITE), "map cb");
  ok(uc_mem_map(uc, REGB, 0x1000, UC_PROT_READ | UC_PROT_WRITE), "map regs");
  if (im.mem_size) ok(uc_mem_map(uc, MEMB, up(im.mem_size), UC_PROT_READ | UC_PROT_WRITE), "map mem");
  uint32_t ebreak = 0x00100073u;
  ok(uc_mem_map(uc, RET & ~0xFFFu, 0x1000, UC_PROT_READ | UC_PROT_EXEC), "map ret");
  ok(uc_mem_write(uc, RET, &ebreak, 4), "write ret");
  ok(uc_mem_map(uc, STACK, STACK_LEN, UC_PROT_READ | UC_PROT_WRITE), "map stack");
  /* The control block: the state, then the register block, the memory and its size, as 64-bit words; on ILP32 a pointer is the
     low word of its slot. */
  uint64_t cb[7] = {0};
  memcpy(cb, nf_state_of(in), sizeof(nf_state));
  cb[4] = REGB; cb[5] = MEMB; cb[6] = im.mem_size;
  ok(uc_mem_write(uc, CB, cb, sizeof cb), "write cb");
  ok(uc_mem_write(uc, REGB, nf_regs(in), NF_NUM_REGS * 8), "write regs");
  if (im.mem_size) ok(uc_mem_write(uc, MEMB, nf_mem(in), im.mem_size), "write mem");
  /* The caller's registers as ILP32 leaves them to a callee. */
  uint32_t a0 = CB, ra = RET, sp = STACK + STACK_LEN;
  uc_reg_write(uc, UC_RISCV_REG_X0 + 10, &a0); uc_reg_write(uc, UC_RISCV_REG_X0 + 1, &ra);
  uc_reg_write(uc, UC_RISCV_REG_X0 + 2, &sp);
  static const int kept[] = {3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27};
  enum { NK = sizeof kept / sizeof kept[0] };
  uint32_t keep[NK];
  for (int i = 0; i < NK; i++) { keep[i] = 0x10101010u * (uint32_t)(i + 1); uc_reg_write(uc, UC_RISCV_REG_X0 + kept[i], &keep[i]); }
  /* The registers the code may use as it likes start as junk, so nothing depends on them. */
  static const int free_[] = {5, 6, 7, 10 + 1, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31};
  for (unsigned i = 0; i < sizeof free_ / sizeof free_[0]; i++) {
    uint32_t junk = 0xDEADBEEFu ^ (uint32_t)i;
    uc_reg_write(uc, UC_RISCV_REG_X0 + free_[i], &junk);
  }
  uc_hook h;
  ok(uc_hook_add(uc, &h, UC_HOOK_CODE, in_code, NULL, CODE, CODE + code_n * 4 - 1), "hook code");
  uc_err e = uc_emu_start(uc, CODE, RET, 0, 100000000);
  const char *why = NULL;
  uint32_t pc, sp2, ra2;
  uc_reg_read(uc, UC_RISCV_REG_PC, &pc); uc_reg_read(uc, UC_RISCV_REG_X0 + 2, &sp2); uc_reg_read(uc, UC_RISCV_REG_X0 + 1, &ra2);
  if (e != UC_ERR_OK) why = uc_strerror(e);
  else if (pc != RET) why = "did not return";
  else if (sp2 != sp || ra2 != ra) why = "sp or ra not kept";
  for (int i = 0; i < NK && !why; i++) {
    uint32_t v;
    uc_reg_read(uc, UC_RISCV_REG_X0 + kept[i], &v);
    if (v != keep[i]) why = "a callee-saved register not kept";
  }
  ok(uc_mem_read(uc, CB, nf_state_of(in), sizeof(nf_state)), "read cb");
  ok(uc_mem_read(uc, REGB, nf_regs(in), NF_NUM_REGS * 8), "read regs");
  if (im.mem_size) ok(uc_mem_read(uc, MEMB, nf_mem(in), im.mem_size), "read mem");
  uc_close(uc);
  return why;
}

/* With DIFF set: what differs, the VM's value first. */
static void diff(nf_instance *a, nf_instance *b) {
  const uint64_t *x = (const uint64_t *)nf_state_of(a), *y = (const uint64_t *)nf_state_of(b);
  static const char *f[] = {"pc", "fuel", "status", "halt value"};
  for (int i = 0; i < 4; i++)
    if (x[i] != y[i]) printf("    %s: %llu, not %llu\n", f[i], (unsigned long long)x[i], (unsigned long long)y[i]);
  for (int j = 0; j < NF_NUM_REGS; j++)
    if (nf_regs(a)[j] != nf_regs(b)[j])
      printf("    r%d: %016llx, not %016llx\n", j, (unsigned long long)nf_regs(a)[j], (unsigned long long)nf_regs(b)[j]);
  for (uint64_t j = 0; j < im.mem_size; j++)
    if (nf_mem(a)[j] != nf_mem(b)[j]) printf("    mem[%llu]: %u, not %u\n", (unsigned long long)j, nf_mem(a)[j], nf_mem(b)[j]);
}

int main(int argc, char **argv) {
  if (argc < 3 || nf_init(16ULL << 20) != 0) return 2;
  struct { int model; const char *name; } cpus[] = {{UC_CPU_RISCV32_ANY, "RV32 (any)"},
                                                     {UC_CPU_RISCV32_SIFIVE_E31, "SiFive E31 (RV32IMAC)"}};
  for (unsigned c = 0; c < 2; c++) {
    printf("%s\n", cpus[c].name);
    for (int p = 2; p < argc; p++) {
      load(argv[1], argv[p]);
      nf_state last = {0};
      ran = 0;
      memset(hit, 0, sizeof hit);
      for (uint64_t fuel = 0; fuel < 60; fuel++) {
        nf_clear();
        nf_instance *a = make(fuel), *b = make(fuel);
        nf_run_slow(a);
        const char *why = run_rv32(cpus[c].model, b);
        if (why) { bad = 1; printf("  %s: fuel %llu: %s\n", argv[p], (unsigned long long)fuel, why); continue; }
        /* The halt value's slot means something only once the status is halted (cb in rv32RunScript.sml): otherwise the code may
           leave anything there. */
        nf_state *sa = nf_state_of(a), *sb = nf_state_of(b);
        if (sa->status != NF_HALTED && sb->status == sa->status) sb->halt_code = sa->halt_code;
        if (memcmp(sa, sb, sizeof(nf_state)) != 0 || memcmp(nf_regs(a), nf_regs(b), NF_NUM_REGS * 8) != 0 ||
            memcmp(nf_mem(a), nf_mem(b), im.mem_size) != 0) {
          bad = 1;
          printf("  %s: fuel %llu: MISMATCH\n", argv[p], (unsigned long long)fuel);
          if (getenv("DIFF")) diff(a, b);
        }
        last = *nf_state_of(a);
      }
      size_t used = 0;
      for (size_t w = 0; w < code_n; w++) used += hit[w];
      printf("  %-6s %zu words, %zu of them run; fuel 0 to 59: %llu RV32 instructions; with enough, status %llu at pc %llu\n",
             argv[p], code_n, used, (unsigned long long)ran, (unsigned long long)last.status, (unsigned long long)last.pc);
    }
  }
  printf(bad ? "FAIL\n" : "all agree\n");
  return bad;
}
