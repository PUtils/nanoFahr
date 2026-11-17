/* The C side of nfrun.pnk, for testing: reads one line from stdin, "fuel max_code max_mem max_io max_caps allow_modules allow_hex
   file_hex" with "-" for no bytes, hands it to main through @args, @allow and @file, and prints what main gives @done and the number
   of host calls, "kind x y pc world", then after a run the registers and a hash of memory. @host and @hostio are the test hosts of
   tests/harness.h. Test code only. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t world;
static uint64_t lim[6];
static unsigned char *allow, *file;
static size_t allow_len, file_len;

static void put64(unsigned char *p, uint64_t v) { for (int i = 0; i < 8; i++) p[i] = (unsigned char)(v >> (8 * i)); }
static uint64_t get64(const unsigned char *p) { uint64_t v = 0; for (int i = 7; i >= 0; i--) v = (v << 8) | p[i]; return v; }

static unsigned char *from_hex(const char *hex, size_t *n) {
  size_t chars = strcmp(hex, "-") == 0 ? 0 : strlen(hex);
  unsigned char *b = malloc(chars / 2 + 1);
  for (size_t i = 0; i < chars / 2; i++) { unsigned v; sscanf(hex + 2 * i, "%2x", &v); b[i] = (unsigned char)v; }
  *n = chars / 2;
  return b;
}

void ffiargs(unsigned char *c, long clen, unsigned char *a, long alen) {
  static char line[1 << 24], ah[1 << 23], fh[1 << 23];
  (void)c; (void)clen; (void)alen;
  if (!fgets(line, sizeof line, stdin) ||
      sscanf(line, "%llu %llu %llu %llu %llu %llu %s %s", (unsigned long long *)&lim[0], (unsigned long long *)&lim[1],
             (unsigned long long *)&lim[2], (unsigned long long *)&lim[3], (unsigned long long *)&lim[4],
             (unsigned long long *)&lim[5], ah, fh) != 8) {
    fprintf(stderr, "bad vector\n");
    exit(2);
  }
  allow = from_hex(ah, &allow_len);
  file = from_hex(fh, &file_len);
  for (int i = 0; i < 6; i++) put64(a + 8 * i, lim[i]);
  put64(a + 48, file_len);
  put64(a + 56, allow_len);
}

void ffiallow(unsigned char *c, long clen, unsigned char *a, long alen) { (void)c; (void)clen; memcpy(a, allow, (size_t)alen); }
void ffifile(unsigned char *c, long clen, unsigned char *a, long alen) { (void)c; (void)clen; memcpy(a, file, (size_t)alen); }

static uint64_t up8(uint64_t x) { return (x + 7) / 8 * 8; }

/* After a run, c is k + 32 and k is @base, so the registers and the instance's memory are found by main's layout, read from the file's
   header: the test looks past what @done is given, to compare the final registers and memory too. */
void ffidone(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)clen; (void)a; (void)alen;
  printf("%llu %llu %llu %llu %llu", (unsigned long long)get64(c), (unsigned long long)get64(c + 8),
         (unsigned long long)get64(c + 16), (unsigned long long)get64(c + 24), (unsigned long long)world);
  if (get64(c) == 0) {
    unsigned char *base = c - 32;
    uint64_t m = get64(file + 16), io = get64(file + 24), caps = get64(file + 32);
    unsigned char *mm = base + 320 + up8(allow_len) + up8(file_len) + 8 * caps + (io + 31) / 8 * 8 + (io + 23) / 8 * 8;
    uint64_t hash = 0xcbf29ce484222325ULL;
    for (int r = 0; r < 16; r++) printf(" %llu", (unsigned long long)get64(base + 128 + 8 * r));
    for (uint64_t j = 0; j < m; j++) hash = (hash ^ mm[j]) * 1099511628211ULL;
    printf(" %llu", (unsigned long long)hash);
  }
  printf("\n");
  fflush(stdout);
}

void ffihost(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)clen; (void)alen;
  uint64_t cap = get64(c), x = get64(c + 8), y = get64(c + 16);
  put64(a, x + 3 * y + world + cap);
  world = world + 1;
}

void ffihostio(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)alen;
  uint64_t cap = get64(c), arg = get64(c + 8), lm = get64(c + 16), in_len = (uint64_t)clen - 24;
  uint64_t ret = arg + 3 * in_len + world + cap, n = in_len;
  world = world + 1;
  put64(a, ret);
  if (cap == 7) { put64(a + 8, lm + 1); return; }
  if (n > lm) n = lm;
  for (uint64_t i = 0; i < n; i++) a[16 + i] = (unsigned char)(c[24 + i] + 1);
  put64(a + 8, n);
}
