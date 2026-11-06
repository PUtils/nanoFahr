/* The C side of harness.pnk: reads vector lines from stdin, writes each into the Pancake program's memory, and prints the final state in
   the format of tests/harness.h. Test code only. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t mem_size, fuel, mask, mods, code_len;
static unsigned char *code;
static int have;

static void put64(unsigned char *p, uint64_t v) { for (int i = 0; i < 8; i++) p[i] = (unsigned char)(v >> (8 * i)); }
static uint64_t get64(const unsigned char *p) { uint64_t v = 0; for (int i = 7; i >= 0; i--) v = (v << 8) | p[i]; return v; }

void ffinext(unsigned char *c, long clen, unsigned char *a, long alen) {
  static char line[1 << 26];
  static char hex[1 << 26];
  (void)c; (void)clen; (void)alen;
  memset(a, 0, 64);
  if (!fgets(line, sizeof line, stdin)) return;
  if (sscanf(line, "%llu %llu %llu %llu %s", (unsigned long long *)&mem_size, (unsigned long long *)&fuel,
             (unsigned long long *)&mask, (unsigned long long *)&mods, hex) != 5) return;
  size_t n = strcmp(hex, "-") == 0 ? 0 : strlen(hex) / 2;
  free(code);
  code = malloc(n + 1);
  for (size_t i = 0; i < n; i++) { unsigned v; sscanf(hex + 2 * i, "%2x", &v); code[i] = (unsigned char)v; }
  code_len = n / 8;
  have = 1;
  put64(a, 1); put64(a + 8, mem_size); put64(a + 16, fuel); put64(a + 24, code_len); put64(a + 32, mods);
}

void ffiload(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  memcpy(a + 64, code, code_len * 8);
  memset(a + 64 + code_len * 8, 0, (size_t)alen - 64 - code_len * 8);
}

void ffireport(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen; (void)alen;
  uint64_t pc = get64(a), f = get64(a + 8), st = get64(a + 16), hv = get64(a + 24);
  printf("%llu %llu %llu %llu 0", (unsigned long long)st, (unsigned long long)(st == 1 ? hv : 0), (unsigned long long)pc,
         (unsigned long long)f);
  for (int r = 0; r < 16; r++) printf(" %llu", (unsigned long long)get64(a + 128 + 8 * r));
  uint64_t hash = 0xcbf29ce484222325ULL;
  const unsigned char *m = a + 1024 + 64 + code_len * 8;
  for (uint64_t j = 0; j < mem_size; j++) hash = (hash ^ m[j]) * 1099511628211ULL;
  printf(" %llu\n", (unsigned long long)hash);
  fflush(stdout);
}
