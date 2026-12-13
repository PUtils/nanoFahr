/* FahrGPU's host: the chooser, the translator's runs and the code kept between dispatches (fahrgpu_host.h). */
#include "backend.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef _WIN32
#include <sys/wait.h>
#include <unistd.h>
#endif

/* graphics.md's table, fastest first; the interpreter, last everywhere, is the caller's. */
static const fg_ops *const order[] = {
#ifdef FG_WITH_METAL
    &fg_metal_ops,
#endif
#ifdef FG_WITH_D3D12
    &fg_d3d12_ops,
#endif
#ifdef FG_WITH_VULKAN
    &fg_vulkan_ops,
#endif
    NULL};

typedef struct entry {
    struct entry *next;
    uint8_t *key; /* the kernel's words, or the code, and the shape: compared whole */
    size_t key_len;
    void *pipe;
    uint32_t nbounds; /* the bounds the kernel reads */
} entry;

struct fg_host {
    const fg_ops *ops;
    void *st;
    int hw;
    entry *kept;
};

fg_host *fg_open(const char *only) {
    if (!only) only = getenv("FAHRGPU_BACKEND");
    for (int i = 0; order[i]; i++) {
        if (only && *only && strcmp(only, order[i]->name)) continue;
        void *st = NULL;
        int hw = 0;
        if (order[i]->open(&st, &hw)) continue;
        fg_host *h = calloc(1, sizeof *h);
        if (!h) { order[i]->close(st); return NULL; }
        h->ops = order[i], h->st = st, h->hw = hw;
        return h;
    }
    return NULL;
}

void fg_close(fg_host *h) {
    if (!h) return;
    for (entry *e = h->kept, *n; e; e = n) {
        n = e->next;
        if (e->pipe) h->ops->release(h->st, e->pipe);
        free(e->key);
        free(e);
    }
    h->ops->close(h->st);
    free(h);
}

const char *fg_backend(const fg_host *h) { return h->ops->name; }
int fg_language(const fg_host *h) { return h->ops->language; }
int fg_hw_floats(const fg_host *h) { return h->hw; }

static entry *find(fg_host *h, const uint8_t *key, size_t len) {
    for (entry *e = h->kept; e; e = e->next)
        if (e->key_len == len && !memcmp(e->key, key, len)) return e;
    return NULL;
}

static entry *keep(fg_host *h, const uint8_t *key, size_t len) {
    entry *e = calloc(1, sizeof *e);
    if (!e || !(e->key = malloc(len ? len : 1))) { free(e); return NULL; }
    memcpy(e->key, key, len);
    e->key_len = len;
    e->next = h->kept;
    h->kept = e;
    return e;
}

int fg_dispatch_code(fg_host *h, const void *code, size_t code_len, uint32_t ngroups, uint32_t gs, uint32_t nb, uint32_t *const *bufs,
                     const uint32_t *lens, const uint32_t *info, uint32_t ninfo, double *gpu_seconds) {
    uint8_t *key = malloc(code_len + 8);
    if (!key) return FG_DEVICE_ERROR;
    memcpy(key, &gs, 4);
    memcpy(key + 4, &nb, 4);
    memcpy(key + 8, code, code_len);
    entry *e = find(h, key, code_len + 8);
    if (!e) {
        void *pipe = NULL;
        int r = h->ops->compile(h->st, code, code_len, gs, nb, &pipe);
        if (r) { free(key); return r; }
        if (!(e = keep(h, key, code_len + 8))) { h->ops->release(h->st, pipe); free(key); return FG_DEVICE_ERROR; }
        e->pipe = pipe;
    }
    free(key);
    return h->ops->run(h->st, e->pipe, ngroups, gs, nb, bufs, lens, info, ninfo, gpu_seconds);
}

/* ---- The translator ----

   fgtr reads little-endian words on standard input: the language, 1 for lower_kh T or 0 for lower_kh F, the buffer count, the
   workgroup size, then the kernel's words. It writes a word, how many bounds the kernel reads, then the code; or nothing, and why on
   standard error, if it refuses. */

#ifndef _WIN32
static int run_fgtr(const uint32_t *in, size_t in_words, uint8_t **out, size_t *out_len) {
    const char *path = getenv("FAHRGPU_FGTR");
    if (!path || !*path) path = "fgtr";
    int to[2], from[2];
    if (pipe(to) || pipe(from)) return -1;
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        dup2(to[0], 0), dup2(from[1], 1);
        close(to[0]), close(to[1]), close(from[0]), close(from[1]);
        execlp(path, path, (char *)NULL);
        _exit(127);
    }
    close(to[0]), close(from[1]);
    /* The kernel is written whole before the output is read: fgtr reads all of its input first. */
    const uint8_t *p = (const uint8_t *)in;
    size_t left = in_words * 4;
    while (left) {
        ssize_t k = write(to[1], p, left);
        if (k <= 0) break;
        p += k, left -= (size_t)k;
    }
    close(to[1]);
    size_t cap = 1 << 16, n = 0;
    uint8_t *buf = malloc(cap);
    for (ssize_t k; buf && (k = read(from[0], buf + n, cap - n)) > 0;) {
        n += (size_t)k;
        if (n == cap) {
            uint8_t *b2 = realloc(buf, cap *= 2);
            if (!b2) { free(buf); buf = NULL; }
            else buf = b2;
        }
    }
    close(from[0]);
    int status = 0;
    waitpid(pid, &status, 0);
    if (!buf || left || !WIFEXITED(status) || WEXITSTATUS(status) || n < 4) { free(buf); return 1; }
    *out = buf, *out_len = n;
    return 0;
}
#else
static int run_fgtr(const uint32_t *in, size_t in_words, uint8_t **out, size_t *out_len) {
    (void)in, (void)in_words, (void)out, (void)out_len;
    return -1;
}
#endif

int fg_dispatch(fg_host *h, const uint32_t *kernel, size_t kernel_words, uint32_t ngroups, uint32_t gs, uint32_t nb,
                uint32_t *const *bufs, const uint32_t *lens, const uint32_t *bounds, uint32_t nbounds, double *gpu_seconds) {
    size_t in_words = kernel_words + 4;
    uint32_t *in = malloc(in_words * 4);
    if (!in) return FG_DEVICE_ERROR;
    in[0] = (uint32_t)h->ops->language, in[1] = (uint32_t)h->hw, in[2] = nb, in[3] = gs;
    memcpy(in + 4, kernel, kernel_words * 4);
    entry *e = find(h, (const uint8_t *)in, in_words * 4);
    if (!e) {
        uint8_t *out;
        size_t out_len;
        if (run_fgtr(in, in_words, &out, &out_len)) { free(in); return FG_REFUSED; }
        void *pipe = NULL;
        int r = h->ops->compile(h->st, out + 4, out_len - 4, gs, nb, &pipe);
        if (r || !(e = keep(h, (const uint8_t *)in, in_words * 4))) {
            if (!r) h->ops->release(h->st, pipe);
            free(out), free(in);
            return r ? r : FG_DEVICE_ERROR;
        }
        e->pipe = pipe;
        memcpy(&e->nbounds, out, 4);
        free(out);
    }
    free(in);
    /* The info words: for WGSL and HLSL the shape, then each buffer's length, then bound k for every k the kernel reads (0 past the
       dispatch's, as FahrGPU's bound is). */
    int shape = h->ops->language == FG_WGSL || h->ops->language == FG_HLSL;
    uint32_t ninfo = (shape ? 2 : 0) + nb + e->nbounds;
    uint32_t *info = malloc((ninfo ? ninfo : 1) * 4u), *q = info;
    if (!info) return FG_DEVICE_ERROR;
    if (shape) *q++ = gs, *q++ = ngroups;
    for (uint32_t b = 0; b < nb; b++) *q++ = lens[b];
    for (uint32_t k = 0; k < e->nbounds; k++) *q++ = k < nbounds ? bounds[k] : 0;
    int r = h->ops->run(h->st, e->pipe, ngroups, gs, nb, bufs, lens, info, ninfo, gpu_seconds);
    free(info);
    return r;
}
