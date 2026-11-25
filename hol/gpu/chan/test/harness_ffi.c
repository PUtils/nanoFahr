/* The C side of harness.pnk. Each stdin line is "R max_words max_work max_buffers max_kernels max_kernel_cells max_scratch staging", which lays out a
   fresh GPU block, or "C r5 xa xl ya yl hexbytes", a call whose input bytes are written at xa in the instance's memory. After each
   call it prints the reply, the bytes answered (hex), and the image presented (1 width height words) or 0. Test code only. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GB 1024
#define MB (2u << 20)

static uint64_t *cell(unsigned char *a, uint64_t off) { return (uint64_t *)(a + off); }

static void reset(unsigned char *a, char *p) {
  uint64_t mw = strtoull(p, &p, 10), mk = strtoull(p, &p, 10), mb = strtoull(p, &p, 10), mn = strtoull(p, &p, 10),
           mc = strtoull(p, &p, 10), ms = strtoull(p, &p, 10), sw = strtoull(p, &p, 10);
  memset(a + GB, 0, MB - GB);
  uint64_t *g = cell(a, GB);
  g[1] = mw; g[2] = mk; g[3] = mb; g[4] = mn; g[5] = mc;
  uint64_t next = 4096;
  uint64_t base = (uint64_t)(uintptr_t)a;
#define TAKE(slot, cells) do { g[slot] = base + next; next += 8 * (uint64_t)(cells); } while (0)
  TAKE(10, 2 * mb);
  TAKE(11, mw);
  TAKE(12, mn);
  uint64_t slack = 4 * sw + 8;
  TAKE(13, mc + slack);
  g[14] = slack;
  TAKE(15, sw);
  g[16] = sw;
  TAKE(17, 25);
  TAKE(18, 2 * sw);
  TAKE(19, sw);
  TAKE(23, mw);
  g[24] = ms;
  TAKE(25, ms);
  if (next > MB) { fprintf(stderr, "block too big\n"); exit(2); }
}

void ffinext(unsigned char *c, long clen, unsigned char *a, long alen) {
  static char line[1 << 20];
  (void)c; (void)clen; (void)alen;
  uint64_t *m = (uint64_t *)a;
  for (;;) {
    m[0] = 0;
    if (!fgets(line, sizeof line, stdin)) return;
    char *p = line + 1;
    if (line[0] == 'R') { reset(a, p); continue; }
    m[1] = strtoull(p, &p, 10);
    m[2] = strtoull(p, &p, 10);
    m[3] = strtoull(p, &p, 10);
    m[4] = strtoull(p, &p, 10);
    m[5] = strtoull(p, &p, 10);
    while (*p == ' ') p++;
    for (uint64_t i = 0; i < m[3]; i++) {
      unsigned v; sscanf(p + 2 * i, "%2x", &v);
      a[MB + m[2] + i] = (unsigned char)v;
    }
    m[0] = 1;
    return;
  }
}

void ffireport(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen; (void)alen;
  uint64_t *m = (uint64_t *)a, *g = cell(a, GB);
  printf("%llx ", (unsigned long long)m[6]);
  for (uint64_t i = 0; i < g[0]; i++) printf("%02x", a[MB + m[4] + i]);
  printf(g[0] ? " " : "- ");
  if (g[20]) {
    printf("1 %llu %llu", (unsigned long long)g[21], (unsigned long long)g[22]);
    uint64_t *fr = (uint64_t *)(uintptr_t)g[23];
    for (uint64_t i = 0; i < g[21] * g[22]; i++) printf(" %llx", (unsigned long long)fr[i]);
  } else printf("0");
  printf("\n");
  fflush(stdout);
}
