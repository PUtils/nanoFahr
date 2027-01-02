/* The C side of sysharness.pnk: reads system lines from stdin (tests/nf_sys_run.c's format), lays each system out in the Pancake
   program's memory with every instance apart, as sys_layout asks, and prints each instance's final state and the world. The hosts are
   harness_ffi.c's, with the world shared by every instance. Test code only. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_INST 16
#define IMG (1 << 24)

static unsigned char img[IMG];
static uint64_t total, count, kb[MAX_INST], rb[MAX_INST], mb[MAX_INST], msz[MAX_INST];
static uint64_t world;

static void put64(unsigned char *p, uint64_t v) { for (int i = 0; i < 8; i++) p[i] = (unsigned char)(v >> (8 * i)); }
static uint64_t get64(const unsigned char *p) { uint64_t v = 0; for (int i = 7; i >= 0; i--) v = (v << 8) | p[i]; return v; }

/* n bytes from the image, 8-aligned, returned as an offset from @base. */
static uint64_t alloc(uint64_t n) {
  uint64_t at = total;
  total = total + ((n + 7) & ~(uint64_t)7);
  if (total > IMG) { fprintf(stderr, "system too large\n"); exit(2); }
  return at;
}

void ffinext(unsigned char *c, long clen, unsigned char *a, long alen) {
  static char line[1 << 24];
  static char hex[1 << 24];
  (void)c; (void)clen; (void)alen;
  uint64_t base = get64(a);
  memset(a + 8, 0, 56);
  if (!fgets(line, sizeof line, stdin)) return;
  char *rest = strchr(line, ';');
  if (rest == NULL) { fprintf(stderr, "bad system: %s", line); exit(2); }
  *rest++ = 0;
  memset(img, 0, sizeof img);
  total = 64;
  count = 0;
  world = 0;
  while (rest != NULL) {
    char *next = strchr(rest, ';');
    if (next != NULL) *next++ = 0;
    unsigned long long m, fuel, mask, mods;
    if (count == MAX_INST || sscanf(rest, "%llu %llu %llu %llu %s", &m, &fuel, &mask, &mods, hex) != 5) {
      fprintf(stderr, "bad instance: %s\n", rest); exit(2);
    }
    uint64_t n = strcmp(hex, "-") == 0 ? 0 : strlen(hex) / 2, clen = n / 8;
    uint64_t k = alloc(128), r = alloc(128), tb = alloc(64 * 8), sb = alloc(24 + 32), ob = alloc(16 + 32), vr = alloc(256);
    uint64_t cd = alloc(clen * 8), mm = alloc(m);
    for (uint64_t i = 0; i < clen * 8; i++) { unsigned v; sscanf(hex + 2 * i, "%2x", &v); img[cd + i] = (unsigned char)v; }
    uint64_t tn = 0;
    for (int j = 0; j < 64; j++) if ((mask >> j) & 1) { put64(img + tb + 8 * tn, (uint64_t)j); tn++; }
    uint64_t w[16] = {0, fuel, 0, 0, base + r, base + mm, m, base + cd, clen, mods, base + tb, tn, 32, base + sb, base + ob, base + vr};
    for (int i = 0; i < 16; i++) put64(img + k + 8 * i, w[i]);
    kb[count] = k; rb[count] = r; mb[count] = mm; msz[count] = m;
    count++;
    rest = next;
  }
  uint64_t ks = alloc(8 * count);
  for (uint64_t i = 0; i < count; i++) put64(img + ks + 8 * i, base + kb[i]);
  uint64_t len = 0, sp = total;
  for (char *tok = strtok(line, ","); tok != NULL; tok = strtok(NULL, ",")) {
    uint64_t at = alloc(8);
    put64(img + at, strtoull(tok, NULL, 10));
    len++;
  }
  put64(img, base);
  put64(img + 8, 1); put64(img + 16, total); put64(img + 24, base + ks); put64(img + 32, count); put64(img + 40, base + sp);
  put64(img + 48, len);
  memcpy(a, img, 64);
}

void ffiload(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  memcpy(a + 64, img + 64, (size_t)alen - 64);
}

void ffireport(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen; (void)alen;
  if (get64(a + 56) != 0) { fprintf(stderr, "schedule names a missing instance\n"); exit(2); }
  for (uint64_t i = 0; i < count; i++) {
    const unsigned char *k = a + kb[i];
    uint64_t pc = get64(k), f = get64(k + 8), st = get64(k + 16), hv = get64(k + 24);
    printf("%llu %llu %llu %llu", (unsigned long long)st, (unsigned long long)(st == 1 ? hv : 0), (unsigned long long)pc,
           (unsigned long long)f);
    for (int r = 0; r < 16; r++) printf(" %llu", (unsigned long long)get64(a + rb[i] + 8 * r));
    uint64_t hash = 0xcbf29ce484222325ULL;
    for (uint64_t j = 0; j < msz[i]; j++) hash = (hash ^ a[mb[i] + j]) * 1099511628211ULL;
    printf(" %llu\n", (unsigned long long)hash);
  }
  printf("%llu\n", (unsigned long long)world);
  fflush(stdout);
}

/* The test hosts of tests/nf_sys_run.c, behind the VM's two foreign calls. */
void ffihost(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)clen; (void)alen;
  uint64_t cap = get64(c), x = get64(c + 8), y = get64(c + 16);
  put64(a, x + 3 * y + world + cap);
  world = world + 1;
}

void ffihostio(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)alen;
  uint64_t cap = get64(c), arg = get64(c + 8), lim = get64(c + 16), in_len = (uint64_t)clen - 24;
  uint64_t ret = arg + 3 * in_len + world + cap, n = in_len;
  world = world + 1;
  put64(a, ret);
  if (cap == 7) { put64(a + 8, lim + 1); return; }
  if (n > lim) n = lim;
  for (uint64_t i = 0; i < n; i++) a[16 + i] = (unsigned char)(c[24 + i] + 1);
  put64(a + 8, n);
}
