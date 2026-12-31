/* fgr_run [fd]: fgraster's calls from stdin, for test_fgraster.py. First the calls that must be refused for their arguments or their
   order; then each stdin line is a pixel room and a command buffer's words in hex, and each answer line is fgr_raster's answer, the
   width and height, and the pixels in hex. With fd, the draw seam's calls instead, as the draw runner makes them: fd_init, then
   fd_check with no sources and, if it accepts, fd_raster into width * height words; the answer is fd_check's, or fd_raster's if
   fd_check accepted. Test code only. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "fgraster.h"
#include "fahrdraw.h"

int fd_raster(const uint32_t *words, size_t n, uint32_t width, uint32_t height, uint32_t *px);

#define MAXP (FGR_MAX_SIDE * FGR_MAX_SIDE)

static uint8_t cmd[4 * (FGR_MAX_WORDS + 1)];
static uint32_t pix[MAXP];
static uint32_t wbuf[FGR_MAX_WORDS];
static char line[1 << 24];

static int expect(const char *what, int got, int want) {
    if (got == want) return 0;
    printf("misuse %s: %d, not %d\n", what, got, want);
    return 1;
}

int main(int argc, char **argv) {
    uint32_t w = 0, h = 0;
    int bad = 0, fd = argc > 1 && strcmp(argv[1], "fd") == 0;
    if (fd) {
        fd_info info;
        bad |= expect("fd before init", fd_check(wbuf, 0, 0, &info), FD_E_STATE);
        bad |= expect("fd raster before init", fd_raster(wbuf, 0, 1, 1, pix), FGR_E_STATE);
        bad |= expect("fd init", fd_init(1 << 20), FD_OK);
        bad |= expect("fd init again", fd_init(1 << 20), FD_E_STATE);
        bad |= expect("fd null info", fd_check(wbuf, 0, 0, NULL), FD_E_ARG);
        bad |= expect("fd raster null", fd_raster(wbuf, 0, 1, 1, NULL), FGR_E_ARG);
        printf("misuse %s\n", bad ? "FAILED" : "ok");
    } else {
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
    }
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
        if (n > FGR_MAX_WORDS) n = FGR_MAX_WORDS;
        int r;
        if (fd) {
            fd_info info;
            memcpy(wbuf, cmd, 4 * n);
            r = fd_check(wbuf, n, 0, &info);
            if (r == FD_OK) {
                w = info.width;
                h = info.height;
                r = fd_raster(wbuf, n, w, h, pix);
            }
        } else {
            r = fgr_raster(cmd, 4 * n, pix, cap, &w, &h);
        }
        printf("%d %u %u", r, w, h);
        size_t np = r == FGR_OK ? (size_t)w * h : (cap < 16 ? cap : 16);
        for (size_t i = 0; i < np; i++) printf(" %x", pix[i]);
        printf("\n");
        fflush(stdout);
    }
    return bad;
}
