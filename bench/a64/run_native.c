/* Tests nf_run_native, with nftr's code for the programs here, against nf_run_slow: a program that calls the host, at every fuel from 0
   to 99, with the host's calls compared too; then an instance whose code, length or modules are not the ones translated, which must run
   as its own code says. Usage: run_native DIR */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_vm.h"
#include "nf_file.h"

nf_native_fn a64_t_host, a64_t_loop;

static int bad;
static uint8_t file[1 << 16];
static nf_image im;

typedef struct { uint64_t n, seen[64]; nf_instance *self; int inner; } calls;

static void note(calls *c, uint64_t v) { if (c->n < 64) c->seen[c->n++] = v; }

static uint64_t host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1) {
  calls *c = ctx;
  note(c, cap); note(c, a0); note(c, a1);
  c->inner = nf_run_native(c->self, a64_t_host);
  return 8 * a0;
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
  snprintf(path, sizeof path, "%s/%s.nfb", dir, name);
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  size_t len = fread(file, 1, sizeof file, f);
  fclose(f);
  nf_limits lim = {~0ULL, 1ULL << 26, 1ULL << 16, 16, 1};
  if (nf_parse(file, len, &lim, &im) != NF_FILE_OK) { fprintf(stderr, "%s: refused\n", path); exit(2); }
}

/* An instance of the file with len instructions, zeros after the file's own. */
static nf_instance *make(uint64_t len, uint64_t modules, uint64_t fuel, calls *c) {
  static const uint32_t caps[] = {0, 1};
  nf_instance *in = nf_new(len, im.mem_size, caps, 2, im.io_cap, modules);
  if (!in) { fprintf(stderr, "no room\n"); exit(2); }
  memcpy(nf_code(in), file + im.code_off, (len < im.code_len ? len : im.code_len) * 8);
  memcpy(nf_mem(in), file + im.data_off, im.data_len);
  nf_state_of(in)->fuel = fuel;
  c->self = in;
  nf_set_host(in, host, host_io, c);
  return in;
}

static void same(const char *what, uint64_t i, nf_instance *a, nf_instance *b) {
  if (memcmp(nf_state_of(a), nf_state_of(b), sizeof(nf_state)) != 0 || memcmp(nf_regs(a), nf_regs(b), NF_NUM_REGS * 8) != 0 ||
      memcmp(nf_mem(a), nf_mem(b), im.mem_size) != 0) {
    bad = 1;
    printf("%s %llu: MISMATCH\n", what, (unsigned long long)i);
  }
}

static void against_slow(const char *what, uint64_t i, uint64_t len, uint64_t modules, uint64_t fuel, nf_native_fn *fn, int change) {
  static calls c[2];
  memset(c, 0, sizeof c);
  nf_clear();
  nf_instance *a = make(len, modules, fuel, &c[0]), *b = make(len, modules, fuel, &c[1]);
  if (change) { nf_code(a)[i] ^= 1; nf_code(b)[i] ^= 1; }
  nf_run_slow(a);
  if (nf_run_native(b, fn) != NF_API_OK) { bad = 1; printf("%s: not run\n", what); }
  same(what, i, a, b);
  if (c[0].n != c[1].n || memcmp(c[0].seen, c[1].seen, sizeof c[0].seen) != 0 || (c[1].n > 0 && c[1].inner != NF_API_BUSY)) {
    bad = 1;
    printf("%s %llu: the host saw other calls\n", what, (unsigned long long)i);
  }
}

static void not_nftrs(nf_state *k, void (*step)(nf_state *)) { (void)step; k->status = NF_TRAP_HOST_FAULT; }

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  nf_native_fn *before = NULL;
  if (nf_run_native(NULL, before) != NF_API_BUSY) { bad = 1; printf("run before nf_init\n"); }
  if (nf_init(16ULL << 20) != 0) return 2;
  load(argv[1], "host");
  for (uint64_t fuel = 0; fuel < 100; fuel++) against_slow("host, fuel", fuel, im.code_len, im.modules, fuel, a64_t_host, 0);
  if (!bad) printf("host   fuel 0 to 99 ok\n");
  load(argv[1], "loop");
  /* Each bit 0 of the code changed in turn, then other lengths, other modules, no function, and one nftr did not write. */
  for (uint64_t i = 0; i < 8 * im.code_len; i++) against_slow("changed byte", i, im.code_len, im.modules, 59, a64_t_loop, 1);
  against_slow("one more instruction", 0, im.code_len + 1, im.modules, 59, a64_t_loop, 0);
  against_slow("one instruction less", 0, im.code_len - 1, im.modules, 59, a64_t_loop, 0);
  against_slow("other modules", 0, im.code_len, im.modules ^ 1, 59, a64_t_loop, 0);
  against_slow("another program's function", 0, im.code_len, im.modules, 59, a64_t_host, 0);
  against_slow("no function", 0, im.code_len, im.modules, 59, NULL, 0);
  against_slow("not nftr's", 0, im.code_len, im.modules, 59, not_nftrs, 0);
  if (!bad) printf("changed code ok\n");
  return bad;
}
