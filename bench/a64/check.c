/* Runs the Arm64 code of nftr (with NFTR defined) or bench/ntl_a64.py for each program here against vm.pnk's vm_run (nf_run_slow),
   from the program's start with every fuel from 0 to 59, and compares the whole final state: pc, fuel, status, halt value, registers and memory. Between them the programs
   stop in every way a block can: out of fuel at each instruction, on each kind of trap, and halted. Usage: check_a64 DIR */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_vm.h"
#include "nf_file.h"

#ifdef NFTR
typedef nf_native_fn code_fn;
#define RUN(f, in) nf_run_native(in, f)
#else
typedef void code_fn(nf_state *);
#define RUN(f, in) (f)(nf_state_of(in))
#endif
code_fn a64_t_mem, a64_t_div, a64_t_jrbad, a64_t_jrmid, a64_t_end, a64_t_loop, a64_t_sel;
static const char *names[] = {"mem", "div", "jrbad", "jrmid", "end", "loop", "sel"};
static code_fn *fns[] = {a64_t_mem, a64_t_div, a64_t_jrbad, a64_t_jrmid, a64_t_end, a64_t_loop, a64_t_sel};

int main(int argc, char **argv) {
  if (argc < 2 || nf_init(16ULL << 20) != 0) return 2;
  int bad = 0;
  for (int p = 0; p < 7; p++) {
    char path[4096];
    snprintf(path, sizeof path, "%s/%s.nfb", argv[1], names[p]);
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); return 2; }
    static uint8_t b[1 << 16];
    size_t len = fread(b, 1, sizeof b, f);
    fclose(f);
    nf_limits lim = {~0ULL, 1ULL << 26, 1ULL << 16, 16, 1};
    nf_image im;
    if (nf_parse(b, len, &lim, &im) != NF_FILE_OK) return 2;
    nf_state last = {0};
    for (uint64_t fuel = 0; fuel < 60; fuel++) {
      nf_clear();
      nf_instance *in[2];
      for (int j = 0; j < 2; j++) {
        in[j] = nf_new(im.code_len, im.mem_size, NULL, 0, im.io_cap, im.modules);
        memcpy(nf_code(in[j]), b + im.code_off, im.code_len * 8);
        memcpy(nf_mem(in[j]), b + im.data_off, im.data_len);
        nf_state_of(in[j])->fuel = fuel;
      }
      nf_run_slow(in[0]);
      RUN(fns[p], in[1]);
      if (memcmp(nf_state_of(in[0]), nf_state_of(in[1]), sizeof(nf_state)) != 0 ||
          memcmp(nf_regs(in[0]), nf_regs(in[1]), NF_NUM_REGS * 8) != 0 ||
          memcmp(nf_mem(in[0]), nf_mem(in[1]), im.mem_size) != 0) {
        bad = 1;
        printf("%s: fuel %llu: MISMATCH\n", names[p], (unsigned long long)fuel);
      }
      last = *nf_state_of(in[0]);
    }
    printf("%-6s fuel 0 to 59 ok; with enough, status %llu at pc %llu\n", names[p], (unsigned long long)last.status,
           (unsigned long long)last.pc);
  }
  return bad;
}
