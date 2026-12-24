/* The draw seam's names over fgraster, for a runner that calls fahrdraw's fd_init and fd_check and the rasteriser's fd_raster (the
   microFahr draw runner's host/mfdraw.c): the checker is fahrdraw's own, compiled into this library, so libfahrdraw.a is not linked
   beside it. Only fd_init, fd_check and fd_raster are given; nothing else of fahrdraw.h. These three are this archive's only global
   names without the fgr_ prefix, in an object of their own that a program linking fgraster.h alone never pulls in. */
#include "fahrdraw.h"
#include "fgraster.h"

int fgr_ready(void);
int fgr_check_words(const uint32_t *words, size_t n, uint64_t sources, uint32_t *width, uint32_t *height, uint32_t *commands);
int fgr_raster_words(const uint32_t *words, size_t n, uint32_t width, uint32_t height, uint32_t *pixels);

/* fahrdraw's fd_init: fgraster's memory is fixed, so heap_bytes is not used. FD_E_STATE if called twice or the memory is not had. */
int fd_init(uint64_t heap_bytes) {
    (void)heap_bytes;
    return fgr_init() == FGR_OK ? FD_OK : FD_E_STATE;
}

/* fahrdraw's fd_check, answer for answer: the same checker on the same words. */
int fd_check(const uint32_t *words, size_t n, size_t sources, fd_info *info) {
    if (!fgr_ready()) return FD_E_STATE;
    if (info == NULL || (words == NULL && n != 0)) return FD_E_ARG;
    if (n > FGR_MAX_WORDS) return FD_E_ARG;
    uint32_t w, h, c;
    int r = fgr_check_words(words, n, sources, &w, &h, &c);
    if (r != FD_OK) return r;
    info->width = w;
    info->height = h;
    info->commands = c;
    return FD_OK;
}

/* The draw seam's entry: the n words, checked again here so no unchecked buffer is run, drawn into px, width * height words. 0, or
   nonzero and nothing written: the buffer refused (fahrdraw's FD_E_* number), width and height not the buffer's (FGR_E_ARG), or
   fgraster not started (FGR_E_STATE). */
int fd_raster(const uint32_t *words, size_t n, uint32_t width, uint32_t height, uint32_t *px) {
    if (!fgr_ready()) return FGR_E_STATE;
    if (words == NULL || px == NULL || n > FGR_MAX_WORDS) return FGR_E_ARG;
    return fgr_raster_words(words, n, width, height, px);
}
