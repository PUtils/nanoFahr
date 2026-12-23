/* What each API's code gives the host (host.c). Not part of the interface. */
#ifndef FAHRGPU_BACKEND_H
#define FAHRGPU_BACKEND_H

#include "fahrgpu_host.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct fg_ops {
    const char *name;
    int language;
    /* Opens the device; *hw is whether its code is to use the GPU's own float add, sub and mul (lower_kh T). 0 if it conforms. */
    int (*open)(void **st, int *hw);
    void (*close)(void *st);
    /* Compiles code for workgroups of gs threads on nb buffers; *pipe is what run takes. */
    int (*compile)(void *st, const void *code, size_t len, uint32_t gs, uint32_t nb, void **pipe);
    void (*release)(void *st, void *pipe);
    int (*run)(void *st, void *pipe, uint32_t ngroups, uint32_t gs, uint32_t nb, uint32_t *const *bufs, const uint32_t *lens,
               const uint32_t *info, uint32_t ninfo, double *gpu_seconds);
    /* What names the device and what its results may depend on: its name and IDs, and its driver's or the OS's version. */
    const char *(*device_key)(void *st);
    /* What the device promises: the most threads in a workgroup, workgroups in a dispatch, and words of workgroup memory. A dispatch
       past them is refused (FG_TOO_LARGE) before anything runs: past them, an API's behaviour is undefined, not an error. */
    void (*limits)(void *st, uint32_t *max_gs, uint32_t *max_groups, uint32_t *max_shared);
} fg_ops;

/* Kept verdicts (host.c): 1 pass, 0 fail, -1 none kept for the key. */
int fg_cache_get(const char *key);
void fg_cache_put(const char *key, int pass);

/* The first slot below b that names the same memory as slot b, or b: such slots are one buffer on the GPU too. */
static inline uint32_t fg_first(uint32_t *const *bufs, uint32_t b) {
    for (uint32_t a = 0; a < b; a++)
        if (bufs[a] == bufs[b]) return a;
    return b;
}

extern const fg_ops fg_metal_ops, fg_vulkan_ops, fg_d3d12_ops;

#ifdef __cplusplus
}
#endif

#endif
