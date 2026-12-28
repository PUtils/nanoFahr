/* Runs bench/ntl_a64.py's code for each program here, with the optimisations NTL_A64_OPT names, against vm.pnk's vm_run
   (nf_run_slow), from the program's start with every fuel from 0 to FUEL (default 4000), and compares the whole final state: pc,
   fuel, status, halt value, registers and memory. The programs make each guard of docs/design/optimizer.md fail, as well as hold.
   Usage: check_opt DIR [FUEL] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_vm.h"
#include "nf_file.h"

typedef void code_fn(nf_state *);
code_fn a64_o_oob, a64_o_copy, a64_o_hist, a64_o_search;
static const char *names[] = {"oob", "copy", "hist", "search"};
static code_fn *fns[] = {a64_o_oob, a64_o_copy, a64_o_hist, a64_o_search};

int main(int argc, char **argv) {
  if (argc < 2 || nf_init(16ULL << 20) != 0) return 2;
  uint64_t top = argc > 2 ? strtoull(argv[2], 0, 10) : 4000;
  int bad = 0;
  for (int p = 0; p < 4; p++) {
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
    int fails = 0;
    for (uint64_t fuel = 0; fuel <= top; fuel++) {
      nf_clear();
      nf_instance *in[2];
      for (int j = 0; j < 2; j++) {
        in[j] = nf_new(im.code_len, im.mem_size, NULL, 0, im.io_cap, im.modules);
        memcpy(nf_code(in[j]), b + im.code_off, im.code_len * 8);
        memcpy(nf_mem(in[j]), b + im.data_off, im.data_len);
        nf_state_of(in[j])->fuel = fuel;
      }
      nf_run_slow(in[0]);
      fns[p](nf_state_of(in[1]));
      if (memcmp(nf_state_of(in[0]), nf_state_of(in[1]), sizeof(nf_state)) != 0 ||
          memcmp(nf_regs(in[0]), nf_regs(in[1]), NF_NUM_REGS * 8) != 0 ||
          memcmp(nf_mem(in[0]), nf_mem(in[1]), im.mem_size) != 0) {
        bad = 1;
        if (fails++ < 5)
          printf("%s: fuel %llu: MISMATCH pc %llu/%llu status %llu/%llu\n", names[p], (unsigned long long)fuel,
                 (unsigned long long)nf_state_of(in[0])->pc, (unsigned long long)nf_state_of(in[1])->pc,
                 (unsigned long long)nf_state_of(in[0])->status, (unsigned long long)nf_state_of(in[1])->status);
      }
      last = *nf_state_of(in[0]);
    }
    printf("%-6s fuel 0 to %llu %s; with enough, status %llu at pc %llu\n", names[p], (unsigned long long)top,
           fails ? "MISMATCH" : "ok", (unsigned long long)last.status, (unsigned long long)last.pc);
  }
  return bad;
}
