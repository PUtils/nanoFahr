/* FahrGPU's host: runs a FahrGPU dispatch on a GPU, through one of the platform's APIs, with the code the proved translations write.

   The translations (hol/gpu/backend) are proved to compute FahrGPU's dispatch given each language's specification; this file's code is
   not proved. It picks a device, turns a kernel into the API's code, binds the buffers, dispatches and reads the buffers back. What
   the result rests on beyond the proofs, the driver and the GPU, is the vendor's (docs/design/graphics.md, "How much a program trusts
   the GPU"): a dispatch that must be exact runs on FahrGPU's interpreter instead, and a caller that has no backend uses it always.

   Rules for the caller:

   1. One fg_host per thread; it is not thread safe.
   2. A buffer passed to fg_dispatch_code or fg_dispatch is read and written in place, and nothing else is.
   3. A nonzero return means nothing was dispatched and the buffers are as they were: the caller runs the dispatch on the interpreter. */
#ifndef FAHRGPU_HOST_H
#define FAHRGPU_HOST_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
    FG_OK = 0,
    FG_NO_BACKEND = 1,   /* no API on this platform conforms, or none is built in */
    FG_REFUSED = 2,      /* the translation refused the kernel, or the backend's compiler did */
    FG_DEVICE_ERROR = 3, /* the API failed while dispatching */
    FG_TOO_LARGE = 4     /* a buffer or the grid is over what the device takes */
};

/* The languages a backend takes: what the translator is asked for. */
enum { FG_MSL = 0, FG_SPIRV = 1, FG_WGSL = 2, FG_HLSL = 3 };

typedef struct fg_host fg_host;

/* Picks the backend: the platform's APIs in order (graphics.md's table), the first that opens and conforms. only, if not NULL, names
   one backend ("metal", "vulkan", "d3d12") and no other is tried. NULL if none opens: the caller uses the interpreter. FAHRGPU_BACKEND
   in the environment, if set, is used as only. */
fg_host *fg_open(const char *only);
void fg_close(fg_host *h);

/* The backend's name, its language, and whether it uses the GPU's own float addition, subtraction and multiplication where exact
   (lower_kh T): the translator is to be asked for that lowering, or for the integer code (lower_kh F) if 0. */
const char *fg_backend(const fg_host *h);
int fg_language(const fg_host *h);
int fg_hw_floats(const fg_host *h);

/* A dispatch of code already translated for this backend's language and lowering: ngroups workgroups of gs threads, on nb buffers,
   buffer b being lens[b] words at bufs[b], and the info words the kernel reads (each buffer's length, then the bounds; for WGSL and
   HLSL gs and ngroups first). code is text for MSL, WGSL and HLSL, and SPIR-V's words as bytes. gpu_seconds, if not NULL, is the time
   the GPU took. */
int fg_dispatch_code(fg_host *h, const void *code, size_t code_len, uint32_t ngroups, uint32_t gs, uint32_t nb, uint32_t *const *bufs,
                     const uint32_t *lens, const uint32_t *info, uint32_t ninfo, double *gpu_seconds);

/* A dispatch of a kernel in FahrGPU's format (its words, as gpu.load takes them), with nbounds bounds: translated by fgtr, the proved
   translator compiled with CakeML (FAHRGPU_FGTR names it, else "fgtr" on the PATH), and its code kept for the next dispatch of the
   same words, buffer count and workgroup size. */
int fg_dispatch(fg_host *h, const uint32_t *kernel, size_t kernel_words, uint32_t ngroups, uint32_t gs, uint32_t nb,
                uint32_t *const *bufs, const uint32_t *lens, const uint32_t *bounds, uint32_t nbounds, double *gpu_seconds);

#ifdef __cplusplus
}
#endif

#endif
