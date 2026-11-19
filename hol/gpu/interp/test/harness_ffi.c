/* The C side of harness.pnk. Each stdin line is an image: a cell count, then the cells, each a decimal value or r<offset>, an address
   that many bytes from the image's start. The image is written from @base; after the dispatch every cell is printed in hex. Test code
   only. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t ncells;

void ffinext(unsigned char *c, long clen, unsigned char *a, long alen) {
  static char line[1 << 24];
  (void)c; (void)clen;
  uint64_t *m = (uint64_t *)a;
  memset(a, 0, 256);
  if (!fgets(line, sizeof line, stdin)) return;
  char *p = line;
  ncells = strtoull(p, &p, 10);
  if (ncells == 0 || ncells * 8 > (size_t)alen) return;
  for (size_t i = 0; i < ncells; i++) {
    while (*p == ' ') p++;
    if (*p == 'r') { p++; m[i] = (uint64_t)(uintptr_t)a + strtoull(p, &p, 10); }
    else m[i] = strtoull(p, &p, 10);
  }
  m[24] = 1;
}

void ffireport(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen; (void)alen;
  uint64_t *m = (uint64_t *)a;
  for (size_t i = 0; i < ncells; i++) printf(i ? " %llx" : "%llx", (unsigned long long)m[i]);
  printf("\n");
  fflush(stdout);
}
