/* The C side of fgraster.h: CakeML's runtime set up once, and each call's words, buffers and arena laid out in the Pancake program's
   memory as the interpreter's harness lays them out (test/checkload.py's image), one 64-bit cell a word.

   The memory, in cells from the program's base, fixed at fgr_init:
     K     the control block, 40 cells
     C     the checker's block, 8 cells
     KW    the raster kernel's words, copied once
     L     the loader's block, FGR_CAP cells
     CMD   the command buffer, up to FGR_MAX_WORDS
     SRC   the sources buffer, one word 0
     BT    the buffer table, three handles of two cells
     BD    the two bounds
     AR    the arena, FGR_ASZ cells
     IMG   the image, up to FGR_MAX_SIDE squared */
#include <stdlib.h>
#include <string.h>

#include "fgraster.h"

extern void fgr_cml_main(void);
extern void *fgr_cml_heap;
extern void *fgr_cml_stack;
extern void *fgr_cml_stackend;
extern void fgr_pk_check(uint64_t c);
extern void fgr_pk_run(uint64_t k);

/* The raster kernel's words and what the loader and layout need for it, written by gen_kernel.py from fahrdraw's kernel. */
extern const uint32_t fgr_kernel_words[];
extern const size_t fgr_kernel_n;
extern const size_t fgr_cap;
extern const size_t fgr_asz;

#define GS 64
#define MIB (1024ULL * 1024ULL)
#define STOP_BOUND 255   /* fahrdraw's FD_STOP_BOUND */

static int ready;
static uint8_t *base, *top;
static uint8_t *K, *C, *KW, *L, *CMD, *SRC, *BT, *BD, *AR, *IMG;

static void put(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static uint64_t get(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static uint64_t addr(const uint8_t *p) { return (uint64_t)(uintptr_t)p; }

/* The runtime's exits: the program never takes them, so they stop the process. */
void fgr_cml_exit(int arg) { exit(arg ? arg : 1); }
void fgr_cml_err(int arg) { fgr_cml_exit(arg); }

/* main's only foreign call: where the Pancake program's memory starts. */
void ffifgrbase(uint8_t *c, long clen, uint8_t *a, long alen) {
    (void)c; (void)clen; (void)alen;
    base = a;
}

int fgr_abi_version(void) { return FGR_ABI_VERSION; }

int fgr_init(void) {
    if (ready) return FGR_E_STATE;
    uint64_t cells = 40 + 8 + fgr_kernel_n + fgr_cap + FGR_MAX_WORDS + 1 + 6 + 2 + fgr_asz + (uint64_t)FGR_MAX_SIDE * FGR_MAX_SIDE;
    uint64_t heap = (cells * 8 + 2 * MIB + MIB - 1) / MIB * MIB, stack = 8 * MIB;
    fgr_cml_heap = malloc((size_t)(heap + stack));
    if (fgr_cml_heap == NULL) return FGR_E_STATE;
    fgr_cml_stack = (uint8_t *)fgr_cml_heap + heap;
    fgr_cml_stackend = (uint8_t *)fgr_cml_stack + stack;
    fgr_cml_main();
    top = fgr_cml_stack;
    if (base == NULL || base < (uint8_t *)fgr_cml_heap || base >= top || (uint64_t)(top - base) < cells * 8) return FGR_E_STATE;
    K = base;
    C = K + 8 * 40;
    KW = C + 8 * 8;
    L = KW + 8 * fgr_kernel_n;
    CMD = L + 8 * fgr_cap;
    SRC = CMD + 8ULL * FGR_MAX_WORDS;
    BT = SRC + 8;
    BD = BT + 8 * 6;
    AR = BD + 8 * 2;
    IMG = AR + 8 * fgr_asz;
    for (size_t i = 0; i < fgr_kernel_n; i++) put(KW + 8 * i, fgr_kernel_words[i]);
    ready = 1;
    return FGR_OK;
}

/* The words into CMD, from bytes low first or from 32-bit words. */
static void put_words(const uint8_t *bytes, const uint32_t *words, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint64_t v;
        if (bytes) {
            const uint8_t *b = bytes + 4 * i;
            v = (uint64_t)b[0] | (uint64_t)b[1] << 8 | (uint64_t)b[2] << 16 | (uint64_t)b[3] << 24;
        } else {
            v = words[i];
        }
        put(CMD + 8 * i, v);
    }
    put(SRC, 0);
}

/* fahrdraw's checker on the n words in CMD, as fd_check runs it, with a sources buffer of ilen words. */
static int check(size_t n, uint64_t ilen, uint64_t *w, uint64_t *h, uint64_t *count) {
    memset(C, 0, 8 * 8);
    put(C, addr(CMD));
    put(C + 8, n);
    put(C + 48, ilen);
    fgr_pk_check(addr(C));
    int r = (int)get(C + 16);
    if (r != 0) return r;
    *w = get(C + 24);
    *h = get(C + 32);
    *count = get(C + 40);
    if (*w == 0 || *h == 0 || *w > FGR_MAX_SIDE || *h > FGR_MAX_SIDE) return FGR_E_RUN;   /* the checker promises otherwise */
    return 0;
}

/* The dispatch over the n checked words in CMD: buffer 0 the commands, 1 the image, 2 the sources; bounds the command count and
   FD_STOP_BOUND. Then the image's low 32 bits of each cell into pixels. */
static int run(size_t n, uint64_t w, uint64_t h, uint64_t count, uint32_t *pixels) {
    uint64_t npix = w * h;
    memset(K, 0, 8 * 40);
    memset(L, 0, 8 * fgr_cap);
    memset(AR, 0, 8 * fgr_asz);
    memset(IMG, 0, 8 * npix);
    put(BT, addr(CMD));
    put(BT + 8, n);
    put(BT + 16, addr(IMG));
    put(BT + 24, npix);
    put(BT + 32, addr(SRC));
    put(BT + 40, 1);
    put(BD, count);
    put(BD + 8, STOP_BOUND);
    put(K + 8 * 6, addr(BT));
    put(K + 8 * 7, 3);
    put(K + 8 * 10, addr(BD));
    put(K + 8 * 11, 2);
    put(K + 8 * 25, addr(KW));
    put(K + 8 * 26, fgr_kernel_n);
    put(K + 8 * 27, addr(L));
    put(K + 8 * 28, fgr_cap);
    put(K + 8 * 29, addr(AR));
    put(K + 8 * 30, fgr_asz);
    put(K + 8 * 31, GS);
    put(K + 8 * 32, (npix + GS - 1) / GS);
    fgr_pk_run(addr(K));
    if (get(K + 8 * 33) != 3) return FGR_E_RUN;
    for (uint64_t i = 0; i < npix; i++) pixels[i] = (uint32_t)get(IMG + 8 * i);
    return FGR_OK;
}

int fgr_raster(const uint8_t *cmd, size_t cmd_bytes, uint32_t *pixels, size_t pixel_cap, uint32_t *width, uint32_t *height) {
    if (!ready) return FGR_E_STATE;
    if (cmd == NULL || pixels == NULL || width == NULL || height == NULL) return FGR_E_ARG;
    if (cmd_bytes % 4 != 0 || cmd_bytes / 4 > FGR_MAX_WORDS) return FGR_E_ARG;
    size_t n = cmd_bytes / 4;
    uint64_t w, h, count;
    put_words(cmd, NULL, n);
    int r = check(n, 1, &w, &h, &count);
    if (r != 0) return r;
    *width = (uint32_t)w;
    *height = (uint32_t)h;
    if (pixel_cap < w * h) return FGR_E_ROOM;
    return run(n, w, h, count, pixels);
}

/* For fgr_fd.c: fahrdraw's fd_check and the draw seam's fd_raster over 32-bit words. */
int fgr_ready(void) { return ready; }

int fgr_check_words(const uint32_t *words, size_t n, uint64_t sources, uint32_t *width, uint32_t *height, uint32_t *commands) {
    uint64_t w, h, count;
    put_words(NULL, words, n);
    int r = check(n, sources > 0xFFFFFFFFu ? 0xFFFFFFFFu : sources, &w, &h, &count);
    if (r != 0) return r;
    *width = (uint32_t)w;
    *height = (uint32_t)h;
    *commands = (uint32_t)count;
    return 0;
}

int fgr_raster_words(const uint32_t *words, size_t n, uint32_t width, uint32_t height, uint32_t *pixels) {
    uint64_t w, h, count;
    put_words(NULL, words, n);
    int r = check(n, 1, &w, &h, &count);
    if (r != 0) return r;
    if (w != width || h != height) return FGR_E_ARG;
    return run(n, w, h, count, pixels);
}
