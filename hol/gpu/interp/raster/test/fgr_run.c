/* fgr_run: fgraster's calls from stdin, for test_fgraster.py. First the calls that must be refused for their arguments or their order;
   then each stdin line is a pixel room and a command buffer's words in hex, and each answer line is fgr_raster's answer, the width
   and height, and the pixels in hex. Test code only. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "fgraster.h"

#define MAXP (FGR_MAX_SIDE * FGR_MAX_SIDE)

static uint8_t cmd[4 * (FGR_MAX_WORDS + 1)];
static uint32_t pix[MAXP];
static char line[1 << 24];

static int expect(const char *what, int got, int want) {
    if (got == want) return 0;
    printf("misuse %s: %d, not %d\n", what, got, want);
    return 1;
}

int main(void) {
    uint32_t w = 0, h = 0;
    int bad = 0;
    bad |= expect("abi", fgr_abi_version(), FGR_ABI_VERSION);
    bad |= expect("before init", fgr_raster(cmd, 0, pix, MAXP, &w, &h), FGR_E_STATE);
    bad |= expect("init", fgr_init(), FGR_OK);
    bad |= expect("init again", fgr_init(), FGR_E_STATE);
    bad |= expect("null words", fgr_raster(NULL, 0, pix, MAXP, &w, &h), FGR_E_ARG);
    bad |= expect("null pixels", fgr_raster(cmd, 0, NULL, MAXP, &w, &h), FGR_E_ARG);
    bad |= expect("null size", fgr_raster(cmd, 0, pix, MAXP, NULL, &h), FGR_E_ARG);
    bad |= expect("odd bytes", fgr_raster(cmd, 21, pix, MAXP, &w, &h), FGR_E_ARG);
    bad |= expect("too many words", fgr_raster(cmd, 4 * (FGR_MAX_WORDS + 1), pix, MAXP, &w, &h), FGR_E_ARG);
    bad |= expect("no words", fgr_raster(cmd, 0, pix, MAXP, &w, &h), 1);
    printf("misuse %s\n", bad ? "FAILED" : "ok");
    while (fgets(line, sizeof line, stdin)) {
        char *p = line;
        size_t cap = strtoull(p, &p, 10), n = 0;
        if (cap > MAXP) cap = MAXP;
        for (;;) {
            while (*p == ' ') p++;
            if (*p == '\n' || *p == 0) break;
            unsigned long v = strtoul(p, &p, 16);
            if (n < FGR_MAX_WORDS) { cmd[4 * n] = v; cmd[4 * n + 1] = v >> 8; cmd[4 * n + 2] = v >> 16; cmd[4 * n + 3] = v >> 24; }
            n++;
        }
        w = h = 0;
        memset(pix, 0xAB, 4 * (cap < 16 ? cap : 16));   /* a refusal must leave these */
        int r = fgr_raster(cmd, 4 * (n < FGR_MAX_WORDS ? n : FGR_MAX_WORDS), pix, cap, &w, &h);
        printf("%d %u %u", r, w, h);
        size_t np = r == FGR_OK ? (size_t)w * h : (cap < 16 ? cap : 16);
        for (size_t i = 0; i < np; i++) printf(" %x", pix[i]);
        printf("\n");
        fflush(stdout);
    }
    return bad;
}
