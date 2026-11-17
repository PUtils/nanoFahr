/* The reference for nfrun_ffi.c: the same lines, loaded with nf_parse, nf_grant and nf_init_mem and run with nf_step, the C VM the
   Rocq proofs cover. Prints what nfrun.pnk's main hands @done, "1 error 0 0 0" for a refused file and "0 status halt pc world" after
   a run, followed then by the 16 registers and a hash of memory. Test code only. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_vm.h"
#include "nf_file.h"
#include "harness.h"

static char line[1 << 24], ah[1 << 23], fh[1 << 23];

static uint8_t *from_hex(const char *hex, uint64_t *n) {
  size_t chars = strcmp(hex, "-") == 0 ? 0 : strlen(hex);
  uint8_t *b = malloc(chars / 2 + 1);
  for (size_t i = 0; i < chars / 2; i++) { unsigned v; sscanf(hex + 2 * i, "%2x", &v); b[i] = (uint8_t)v; }
  *n = chars / 2;
  return b;
}

int main(void) {
  while (fgets(line, sizeof line, stdin)) {
    unsigned long long fuel, mc, mm, mi, mk, ao;
    uint64_t len, alen, world = 0;
    nf_limits lim;
    nf_image img;
    nf_prog p;
    nf_state s;
    if (sscanf(line, "%llu %llu %llu %llu %llu %llu %s %s", &fuel, &mc, &mm, &mi, &mk, &ao, ah, fh) != 8) return 2;
    uint8_t *file = from_hex(fh, &len), *allow = from_hex(ah, &alen);
    lim.max_code = mc; lim.max_mem = mm; lim.max_io = mi; lim.max_caps = mk; lim.allow_modules = ao;
    int r = nf_parse(file, len, &lim, &img);
    if (r != NF_FILE_OK) { printf("1 %d 0 0 0\n", r); free(file); free(allow); continue; }
    uint8_t *granted = calloc(alen + 1, 1);
    if (nf_grant(file, &img, allow, granted, alen) != NF_FILE_OK) {
      printf("1 8 0 0 0\n"); free(granted); free(file); free(allow); continue;
    }
    uint8_t *mem = malloc(img.mem_size + 1), *io = malloc(img.io_cap + 1);
    nf_init_mem(file, &img, mem);
    p.code = file + img.code_off; p.code_len = img.code_len; p.mem = mem; p.mem_size = img.mem_size;
    p.granted = granted; p.granted_len = alen; p.host = test_host; p.host_ctx = &world; p.host_io = test_host_io;
    p.io_buf = io; p.io_cap = img.io_cap; p.modules = img.modules;
    memset(s.regs, 0, sizeof s.regs); s.pc = 0; s.fuel = fuel; s.halt_code = 0; s.status = NF_RUNNING;
    if (nf_check(&p, &s) != NF_CHECK_OK) { printf("nf_check refused a loaded file\n"); return 1; }
    while (s.status == NF_RUNNING) nf_step(&p, &s);
    printf("0 %u %llu %llu %llu", (unsigned)s.status, (unsigned long long)(s.status == NF_HALTED ? s.halt_code : 0),
           (unsigned long long)s.pc, (unsigned long long)world);
    uint64_t hash = 0xcbf29ce484222325ULL;
    for (int i = 0; i < NF_NUM_REGS; i++) printf(" %llu", (unsigned long long)s.regs[i]);
    for (uint64_t j = 0; j < img.mem_size; j++) hash = (hash ^ mem[j]) * 1099511628211ULL;
    printf(" %llu\n", (unsigned long long)hash);
    free(mem); free(io); free(granted); free(file); free(allow);
  }
  return 0;
}
