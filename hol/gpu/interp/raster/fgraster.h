/* fgraster: a fahrdraw command buffer to pixels, on FahrGPU's interpreter.

   fgr_raster checks the buffer with fahrdraw's checker (fahrdraw/core/fd.pnk, the code behind fd_check) and, if it is accepted, runs
   fahrdraw's raster kernel (fahrdraw/kernel/raster.fgk) over it, one thread per pixel, on FahrGPU's interpreter (gpu.pnk, gpuops.pnk,
   gpuload.pnk). Both are one Pancake program compiled by CakeML; this library's C copies the words in and the pixels out. The image
   is fahrdraw's specification's, by fahrdraw's raster_correct and the interpreter's proof against FahrGPU's definition.

   Bounds: fgr_init takes one fixed block of memory; fgr_raster allocates nothing, reads at most 4 * FGR_MAX_WORDS bytes and writes at
   most pixel_cap words. It keeps no pointer it is given. Not thread safe: one call at a time.

   Symbols: besides the three functions below, the library defines only names that start with fgr_ (its CakeML runtime's, renamed
   from cml_ and cake_) and ffifgrbase, so it links beside another CakeML program. */
#ifndef FGRASTER_H
#define FGRASTER_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define FGR_ABI_VERSION 1       /* bumped only when an existing symbol changes meaning */
#define FGR_MAX_SIDE 2048u      /* pixels a side, fahrdraw's FD_MAX_SIDE */
#define FGR_MAX_WORDS 262144u   /* words in a command buffer */

enum {
    FGR_OK = 0,
    /* 1 to 17: the checker refused the buffer, with fahrdraw's FD_E_* number (fahrdraw.h): 1 header, 2 size, 3 command, 4 colour,
       5 rect, 6 triangle, 7 blend, 8 trailing, 12 image, 13 sources, 14 glyph, 15 paint, 16 clip, 17 shape */
    FGR_E_STATE = 32,   /* fgr_init not called, called twice, or its memory not to be had */
    FGR_E_ARG = 33,     /* a null pointer, cmd_bytes not a multiple of 4, or more than 4 * FGR_MAX_WORDS */
    FGR_E_ROOM = 34,    /* pixel_cap less than width * height; width and height are written */
    FGR_E_RUN = 35      /* the interpreter's loader or layout refused the dispatch, which a correct build never does */
};

int fgr_abi_version(void);

/* Once, before fgr_raster: takes the interpreter's memory and stack, about 48 MiB, and keeps it. */
int fgr_init(void);

/* cmd: cmd_bytes bytes, the command buffer's words, 32 bits each, low byte first. There is no sources buffer, so a command that reads
   one (an image, a glyph, a paint with stops or a table) is refused with 13.
   pixels: pixel_cap words, the caller's. On FGR_OK the first width * height are the image, row by row from the top, each a
   premultiplied sRGB pixel with red in the low byte, then green, blue and alpha (fahrdraw's format). The image starts as 0,
   transparent black, under the buffer's commands. A refusal writes nothing to pixels.
   width, height: written when the checker accepts the buffer (FGR_OK and FGR_E_ROOM). */
int fgr_raster(const uint8_t *cmd, size_t cmd_bytes, uint32_t *pixels, size_t pixel_cap, uint32_t *width, uint32_t *height);

#ifdef __cplusplus
}
#endif

#endif
