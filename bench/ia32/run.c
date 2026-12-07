/* The host side of run.sh: runs the IA-32 backend's code for each program in a qemu-system-i386 guest (guest.c) and compares it with
   vm.pnk's vm_run (nf_run_slow). The guest's hand-overs come here, and each is one nf_step: vm.pnk's step, the one ia32_run_correct
   takes as given. For each program and fuel, the whole final state must be the same: pc, fuel, status, halt value, registers and
   memory.
   Usage: run GUEST.bin NFBDIR BINDIR SOCKET NAME:MAXFUEL...: fuel 0 to 59 for each NAME, then MAXFUEL if it is larger. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <signal.h>
#include <spawn.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <poll.h>
#include "nf_vm.h"
#include "nf_file.h"

extern char **environ;
static int fd;

static void wr(const void *p, size_t n) {
  const uint8_t *b = p;
  while (n) { ssize_t k = write(fd, b, n); if (k <= 0) { perror("write"); exit(2); } b += k; n -= (size_t)k; }
}
static void rd(void *p, size_t n) {
  uint8_t *b = p;
  while (n) { ssize_t k = read(fd, b, n); if (k <= 0) { fprintf(stderr, "guest closed\n"); exit(2); } b += k; n -= (size_t)k; }
}
static uint8_t rd1(void) { uint8_t c; rd(&c, 1); return c; }
static void wr32(uint32_t v) { uint8_t b[4] = {(uint8_t)v, (uint8_t)(v >> 8), (uint8_t)(v >> 16), (uint8_t)(v >> 24)}; wr(b, 4); }
static uint32_t rd32(void) { uint8_t b[4]; rd(b, 4); return b[0] | b[1] << 8 | b[2] << 16 | (uint32_t)b[3] << 24; }

/* The same host for both runs: a function of its arguments only. */
static uint64_t host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1) { (void)ctx; return 8 * a0 + a1 + cap; }
static uint64_t host_io(void *ctx, uint32_t cap, uint64_t arg, const uint8_t *in, uint64_t in_len, uint8_t *out, uint64_t out_limit,
                        uint64_t *out_len) {
  (void)ctx; (void)cap;
  uint64_t n = in_len < out_limit ? in_len : out_limit;
  for (uint64_t i = 0; i < n; i++) out[i] = in[i] ^ 0x5A;
  *out_len = n;
  return arg + in_len;
}

static uint8_t file[1 << 20], image[1 << 20];
static nf_image im;
static size_t image_len;

static size_t slurp(const char *path, uint8_t *buf, size_t cap) {
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  size_t n = fread(buf, 1, cap, f);
  fclose(f);
  return n;
}

static nf_instance *make(uint64_t fuel) {
  static const uint32_t caps[] = {0, 1};
  nf_instance *in = nf_new(im.code_len, im.mem_size, caps, 2, im.io_cap, im.modules);
  if (!in) { fprintf(stderr, "no room\n"); exit(2); }
  memcpy(nf_code(in), file + im.code_off, im.code_len * 8);
  memcpy(nf_mem(in), file + im.data_off, im.data_len);
  nf_state_of(in)->fuel = fuel;
  nf_set_host(in, host, host_io, NULL);
  return in;
}

static void send_state(nf_instance *in) {
  wr32((uint32_t)im.mem_size); wr(nf_state_of(in), 32); wr(nf_regs(in), 128); wr(nf_mem(in), im.mem_size);
}
static void take_state(nf_instance *in) {
  if (rd32() != im.mem_size) { fprintf(stderr, "guest: memory size changed\n"); exit(2); }
  rd(nf_state_of(in), 32); rd(nf_regs(in), 128); rd(nf_mem(in), im.mem_size);
}

/* One run at this fuel: returns 1 on a mismatch, and the hand-overs in *steps. */
static int run_one(uint64_t fuel, uint64_t *steps, nf_state *end) {
  nf_clear();
  nf_instance *a = make(fuel), *b = make(fuel);
  nf_run_slow(a);
  wr("R", 1); wr32((uint32_t)image_len); wr(image, image_len); send_state(b);
  *steps = 0;
  for (;;) {
    uint8_t c = rd1();
    take_state(b);
    if (c == 'D') break;
    if (c != 'S') { fprintf(stderr, "guest: bad message %d\n", c); exit(2); }
    nf_step(b);
    (*steps)++;
    wr("T", 1); send_state(b);
  }
  *end = *nf_state_of(a);
  return memcmp(nf_state_of(a), nf_state_of(b), sizeof(nf_state)) != 0 || memcmp(nf_regs(a), nf_regs(b), 128) != 0 ||
         memcmp(nf_mem(a), nf_mem(b), im.mem_size) != 0;
}

int main(int argc, char **argv) {
  if (argc < 6 || nf_init(64ULL << 20) != 0) { fprintf(stderr, "usage: run GUEST.bin NFBDIR BINDIR SOCKET NAME:MAXFUEL...\n"); return 2; }
  int ls = socket(AF_UNIX, SOCK_STREAM, 0);
  struct sockaddr_un sa = {.sun_family = AF_UNIX};
  snprintf(sa.sun_path, sizeof sa.sun_path, "%s", argv[4]);
  unlink(argv[4]);
  if (bind(ls, (struct sockaddr *)&sa, sizeof sa) != 0 || listen(ls, 1) != 0) { perror("socket"); return 2; }
  char chardev[512];
  snprintf(chardev, sizeof chardev, "socket,id=c0,path=%s", argv[4]);
  char *qargv[] = {"qemu-system-i386", "-display", "none", "-monitor", "none", "-m", "128", "-chardev", chardev, "-serial", "chardev:c0",
                   "-device", "isa-debug-exit,iobase=0xf4,iosize=0x04", "-kernel", argv[1], NULL};
  pid_t pid;
  if (posix_spawnp(&pid, "qemu-system-i386", NULL, NULL, qargv, environ) != 0) { perror("qemu"); return 2; }
  struct pollfd pf = {.fd = ls, .events = POLLIN};
  if (poll(&pf, 1, 30000) != 1) { fprintf(stderr, "the guest did not connect\n"); kill(pid, SIGKILL); return 2; }
  fd = accept(ls, NULL, NULL);
  if (fd < 0 || rd1() != 'H') { fprintf(stderr, "no guest\n"); return 2; }
  int bad = 0;
  for (int p = 5; p < argc; p++) {
    char name[256], path[4096];
    unsigned long long maxfuel = 0;
    if (sscanf(argv[p], "%255[^:]:%llu", name, &maxfuel) < 1) return 2;
    snprintf(path, sizeof path, "%s/%s.nfb", argv[2], name);
    size_t len = slurp(path, file, sizeof file);
    nf_limits lim = {~0ULL, 1ULL << 26, 1ULL << 16, 16, 1};
    if (nf_parse(file, len, &lim, &im) != NF_FILE_OK) { fprintf(stderr, "%s: refused\n", path); return 2; }
    snprintf(path, sizeof path, "%s/%s.bin", argv[3], name);
    image_len = slurp(path, image, sizeof image);
    nf_state end = {0};
    uint64_t steps = 0, runs = 0, nbad = 0;
    uint64_t last = maxfuel > 59 ? maxfuel : 59;
    for (uint64_t fuel = 0; fuel <= last; fuel = fuel < 59 ? fuel + 1 : fuel == 59 ? (last > 59 ? last : 60) : last + 1) {
      if (run_one(fuel, &steps, &end)) { nbad++; printf("%s: fuel %llu: MISMATCH\n", name, (unsigned long long)fuel); }
      runs++;
      if (getenv("VERBOSE")) printf("  fuel %llu: %llu hand-overs, status %llu at pc %llu\n", (unsigned long long)fuel,
                                    (unsigned long long)steps, (unsigned long long)end.status, (unsigned long long)end.pc);
    }
    bad |= nbad != 0;
    printf("%-7s %s: %llu runs; at fuel %llu, status %llu at pc %llu, halt value %llu, %llu hand-overs\n", name, nbad ? "FAIL" : "PASS",
           (unsigned long long)runs, (unsigned long long)last, (unsigned long long)end.status,
           (unsigned long long)end.pc, (unsigned long long)end.halt_code, (unsigned long long)steps);
  }
  wr("Q", 1);
  int st;
  waitpid(pid, &st, 0);
  unlink(argv[4]);
  return bad;
}
