/* The hand-over for backend W's modules under node, test code only: web/nf_vm.c's nf_step on the control block of
   docs/design/translator-wasm.md. Built with no C library, as web/nfweb.c is, by emit.sh.

   wbuf is where the page puts the .nfb file; wload parses it with the given fuel and limits and lays out the control block, the
   register block and the instance's memory in this module's memory, and returns the control block's address k, or 0, with the
   parse error then given by werr; wstep(k) is the import nf.step, one nf_step on what the control block holds;
   wref(k) runs nf_step alone until the program stops, for comparison. */
#include <stdint.h>
#include "nf_vm.h"
#include "nf_file.h"

#define EXPORT(name) __attribute__((export_name(#name)))

void *memset(void *p, int v, unsigned long n) {
  unsigned char *b = p;
  for (unsigned long i = 0; i < n; i++) b[i] = (unsigned char)v;
  return p;
}

void *memcpy(void *to, const void *from, unsigned long n) {
  unsigned char *t = to;
  const unsigned char *f = from;
  for (unsigned long i = 0; i < n; i++) t[i] = f[i];
  return to;
}

#define MAX_FILE (1u << 20)
#define MAX_MEM (1u << 24)
#define MAX_IO (1u << 16)

static uint8_t file[MAX_FILE];
static uint8_t mem[MAX_MEM];
static uint8_t io_buf[MAX_IO];
static uint8_t granted[256];
static uint64_t cb[7];
static uint64_t regs[NF_NUM_REGS];
static nf_prog prog;
static uint32_t err;

static uint64_t host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1) { (void)ctx; return cap + a0 + 3 * a1; }

static uint64_t host_io(void *ctx, uint32_t cap, uint64_t arg, uint8_t *buf, uint64_t in_len, uint64_t out_limit,
                        uint64_t *out_len) {
  (void)ctx; (void)buf; (void)in_len; (void)out_limit;
  *out_len = 0;
  return cap + arg;
}

static uint64_t le(const uint8_t *b, int n) {
  uint64_t v = 0;
  for (int i = n - 1; i >= 0; i--) v = v << 8 | b[i];
  return v;
}

EXPORT(werr) uint32_t werr(void) { return err; }

EXPORT(wbuf) uint8_t *wbuf(void) { return file; }

EXPORT(wload) uint32_t wload(uint32_t len, uint64_t fuel, uint64_t max_mem) {
  nf_limits lim = { 1u << 24, max_mem < MAX_MEM ? max_mem : MAX_MEM, MAX_IO, 255, 1 };
  nf_image im;
  int r = nf_parse(file, len, &lim, &im);
  err = (uint32_t)r;
  if (r != NF_FILE_OK) return 0;
  memset(mem, 0, im.mem_size);
  memcpy(mem, file + im.data_off, im.data_len);
  memset(granted, 0, sizeof granted);
  for (uint64_t i = 0; i < im.cap_count; i++) {
    uint64_t c = le(file + 56 + 4 * i, 4);
    if (c < sizeof granted) granted[c] = 1;
  }
  prog.code = file + im.code_off;
  prog.code_len = im.code_len;
  prog.mem = mem;
  prog.mem_size = im.mem_size;
  prog.granted = granted;
  prog.granted_len = sizeof granted;
  prog.host = host;
  prog.host_ctx = 0;
  prog.host_io = host_io;
  prog.io_buf = io_buf;
  prog.io_cap = im.io_cap;
  prog.modules = im.modules;
  memset(regs, 0, sizeof regs);
  cb[0] = 0;
  cb[1] = fuel;
  cb[2] = NF_RUNNING;
  cb[3] = 0;
  cb[4] = (uint64_t)(uintptr_t)regs;
  cb[5] = (uint64_t)(uintptr_t)mem;
  cb[6] = im.mem_size;
  return (uint32_t)(uintptr_t)cb;
}

EXPORT(wstep) void wstep(uint32_t k) {
  uint64_t *c = (uint64_t *)(uintptr_t)k;
  uint64_t *rb = (uint64_t *)(uintptr_t)c[4];
  nf_state s;
  for (int i = 0; i < NF_NUM_REGS; i++) s.regs[i] = rb[i];
  s.pc = c[0];
  s.fuel = c[1];
  s.status = (uint32_t)c[2];
  s.halt_code = c[3];
  nf_step(&prog, &s);
  for (int i = 0; i < NF_NUM_REGS; i++) rb[i] = s.regs[i];
  c[0] = s.pc;
  c[1] = s.fuel;
  c[2] = s.status;
  c[3] = s.halt_code;
}

EXPORT(wref) void wref(uint32_t k) {
  uint64_t *c = (uint64_t *)(uintptr_t)k;
  while (c[2] == NF_RUNNING) wstep(k);
}
