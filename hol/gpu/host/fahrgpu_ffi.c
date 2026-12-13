/* The two calls the channel (hol/gpu/chan/chan.pnk) makes to the host, in CakeML's FFI form, at the compute level (the level cell at
   g+216 set to 2) or, for a dispatch that writes no data buffer, the display level (1). Each call's two byte arrays are in the GPU's own
   block, never the instance's memory, and the channel reads back only what it is about to copy into the buffers the dispatch names.

   @fg_load    conf: the kernel's index, 8 bytes. array: the kernel's words, as gpu.load took them. Kept for the kernel's first
               dispatch; nothing is written back.
   @fg_dispatch conf: little-endian words: the kernel's index, ngroups, gs, nslots, nstaged, then for each slot its staged buffer, for
               each staged buffer its length in words, the bound count and the bounds. array: a status word, then the staged
               buffers' words one after another. The host dispatches them on the GPU, writes the buffers' words back and the status 0;
               any other status means nothing was dispatched, and the channel runs the dispatch on the interpreter.

   fahrgpu_ffi_init gives the calls the host (fg_open's) they run on; with none, every dispatch answers a nonzero status. */
#include "fahrgpu_host.h"

#include <stdlib.h>
#include <string.h>

static fg_host *host;
static struct kept_kernel {
    uint32_t *words;
    size_t n;
} *kernels;
static size_t nkernels;

void fahrgpu_ffi_init(fg_host *h) { host = h; }

static uint32_t rd(const unsigned char *p) { return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24; }
static void wr(unsigned char *p, uint32_t w) { p[0] = (unsigned char)w, p[1] = (unsigned char)(w >> 8), p[2] = (unsigned char)(w >> 16), p[3] = (unsigned char)(w >> 24); }

void ffifg_load(unsigned char *c, long clen, unsigned char *a, long alen) {
    if (clen < 8 || alen < 0 || alen % 4) return;
    uint64_t k = (uint64_t)rd(c) | (uint64_t)rd(c + 4) << 32;
    if (k > (1u << 20)) return;
    if (k >= nkernels) {
        struct kept_kernel *more = realloc(kernels, (size_t)(k + 1) * sizeof *kernels);
        if (!more) return;
        memset(more + nkernels, 0, (size_t)(k + 1 - nkernels) * sizeof *kernels);
        kernels = more, nkernels = (size_t)k + 1;
    }
    uint32_t *w = malloc(alen ? (size_t)alen : 4);
    if (!w) return;
    for (long i = 0; i < alen / 4; i++) w[i] = rd(a + 4 * i);
    free(kernels[k].words);
    kernels[k].words = w, kernels[k].n = (size_t)alen / 4;
}

void ffifg_dispatch(unsigned char *c, long clen, unsigned char *a, long alen) {
    if (alen < 4) return;
    wr(a, FG_REFUSED);
    if (!host || clen < 20 || clen % 4) return;
    size_t nc = (size_t)clen / 4;
    uint32_t k = rd(c), ng = rd(c + 4), gs = rd(c + 8), nslots = rd(c + 12), nstaged = rd(c + 16);
    if (k >= nkernels || !kernels[k].words || nslots > nc || nstaged > nc || 5 + (size_t)nslots + nstaged + 1 > nc) return;
    const unsigned char *map = c + 20, *lens = map + 4 * (size_t)nslots;
    uint32_t nbounds = rd(lens + 4 * (size_t)nstaged);
    const unsigned char *bp = lens + 4 * (size_t)nstaged + 4;
    if (5 + (size_t)nslots + nstaged + 1 + nbounds != nc) return;
    size_t total = 0;
    for (uint32_t s = 0; s < nstaged; s++) total += rd(lens + 4 * s);
    if (4 + 4 * total != (size_t)alen) return;
    uint32_t **staged = calloc(nstaged ? nstaged : 1, sizeof *staged), **bufs = calloc(nslots ? nslots : 1, sizeof *bufs);
    uint32_t *slens = calloc(nslots ? nslots : 1, 4), *bounds = calloc(nbounds ? nbounds : 1, 4);
    int ok = staged && bufs && slens && bounds;
    size_t off = 4;
    for (uint32_t s = 0; ok && s < nstaged; s++) {
        uint32_t n = rd(lens + 4 * s);
        if (!(staged[s] = malloc(n ? 4 * (size_t)n : 4))) { ok = 0; break; }
        for (uint32_t i = 0; i < n; i++) staged[s][i] = rd(a + off + 4 * (size_t)i);
        off += 4 * (size_t)n;
    }
    /* A slot is bound to its staged buffer's memory, so slots naming one buffer share it on the GPU too. */
    for (uint32_t s = 0; ok && s < nslots; s++) {
        uint32_t m = rd(map + 4 * s);
        if (m >= nstaged) { ok = 0; break; }
        bufs[s] = staged[m], slens[s] = rd(lens + 4 * m);
    }
    for (uint32_t i = 0; ok && i < nbounds; i++) bounds[i] = rd(bp + 4 * i);
    int r = ok ? fg_dispatch(host, kernels[k].words, kernels[k].n, ng, gs, nslots, bufs, slens, bounds, nbounds, NULL) : FG_DEVICE_ERROR;
    if (r == FG_OK) {
        off = 4;
        for (uint32_t s = 0; s < nstaged; s++) {
            uint32_t n = rd(lens + 4 * s);
            for (uint32_t i = 0; i < n; i++) wr(a + off + 4 * (size_t)i, staged[s][i]);
            off += 4 * (size_t)n;
        }
    }
    wr(a, (uint32_t)r);
    for (uint32_t s = 0; staged && s < nstaged; s++) free(staged[s]);
    free(staged), free(bufs), free(slens), free(bounds);
}
