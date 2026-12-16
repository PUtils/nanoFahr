/* FahrGPU's host: the chooser, the translator's runs and the code kept between dispatches (fahrgpu_host.h). */
#include "backend.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <windows.h>
#else
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

#include "selftest.h"

/* What a kept verdict depends on beyond the device and its driver: this file's code and the translator's. */
#define FG_HOST_VERSION "3"

/* graphics.md's order, fastest first; the interpreter, last everywhere, is the caller's. macOS uses Metal alone, Windows D3D12 and
   then Vulkan, Linux Vulkan. A backend built in but not in its platform's order (Vulkan on macOS) is used only when named. */
static const struct { const fg_ops *ops; int chosen; } order[] = {
#ifdef FG_WITH_METAL
    {&fg_metal_ops, 1},
#endif
#ifdef FG_WITH_D3D12
    {&fg_d3d12_ops, 1},
#endif
#ifdef FG_WITH_VULKAN
#ifdef __APPLE__
    {&fg_vulkan_ops, 0},
#else
    {&fg_vulkan_ops, 1},
#endif
#endif
    {NULL, 0}};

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

/* ---- Kept verdicts ----

   One line each, "key<TAB>pass" or "key<TAB>fail", in the user's cache folder: ~/Library/Caches/FahrGPU on macOS, %LOCALAPPDATA%\FahrGPU
   on Windows, $XDG_CACHE_HOME/fahrgpu or ~/.cache/fahrgpu elsewhere, or FAHRGPU_CACHE. A key names what the verdict holds for, so a
   new driver, OS, host or translator is a new key and is tested again. */

static void cache_path(char *p, size_t n) {
    const char *d = getenv("FAHRGPU_CACHE");
    if (d && *d) { snprintf(p, n, "%s/verdicts", d); return; }
#if defined(_WIN32)
    snprintf(p, n, "%s\\FahrGPU\\verdicts", getenv("LOCALAPPDATA") ? getenv("LOCALAPPDATA") : ".");
#elif defined(__APPLE__)
    snprintf(p, n, "%s/Library/Caches/FahrGPU/verdicts", getenv("HOME") ? getenv("HOME") : ".");
#else
    if (getenv("XDG_CACHE_HOME") && *getenv("XDG_CACHE_HOME")) snprintf(p, n, "%s/fahrgpu/verdicts", getenv("XDG_CACHE_HOME"));
    else snprintf(p, n, "%s/.cache/fahrgpu/verdicts", getenv("HOME") ? getenv("HOME") : ".");
#endif
}

int fg_cache_get(const char *key) {
    char path[4096], line[2048];
    cache_path(path, sizeof path);
    FILE *f = fopen(path, "r");
    if (!f) return -1;
    int v = -1;
    size_t kl = strlen(key);
    while (fgets(line, sizeof line, f))
        if (!strncmp(line, key, kl) && line[kl] == '\t') v = !strncmp(line + kl + 1, "pass", 4); /* the last line for a key wins */
    fclose(f);
    return v;
}

static void make_dirs(char *path) {
    for (char *p = path + 1; *p; p++)
        if (*p == '/' || *p == '\\') {
            char c = *p;
            *p = 0;
#ifdef _WIN32
            CreateDirectoryA(path, NULL);
#else
            mkdir(path, 0755);
#endif
            *p = c;
        }
}

void fg_cache_put(const char *key, int pass) {
    char path[4096];
    cache_path(path, sizeof path);
    make_dirs(path);
    FILE *f = fopen(path, "a");
    if (!f) return;
    fprintf(f, "%s\t%s\n", key, pass ? "pass" : "fail");
    fclose(f);
}

/* ---- The translator's identity: FNV-1a of its file ---- */

static int find_fgtr(char *p, size_t n) {
    const char *f = getenv("FAHRGPU_FGTR");
    if (f && *f) { snprintf(p, n, "%s", f); return 1; }
    const char *path = getenv("PATH");
#ifdef _WIN32
    const char sep = ';', *exe = "fgtr.exe";
#else
    const char sep = ':', *exe = "fgtr";
#endif
    while (path && *path) {
        const char *e = strchr(path, sep);
        size_t l = e ? (size_t)(e - path) : strlen(path);
        snprintf(p, n, "%.*s/%s", (int)l, path, exe);
        FILE *t = fopen(p, "rb");
        if (t) { fclose(t); return 1; }
        path = e ? e + 1 : NULL;
    }
    return 0;
}

static int translator_id(char *out, size_t n) {
    char p[4096];
    if (!find_fgtr(p, sizeof p)) return 0;
    FILE *f = fopen(p, "rb");
    if (!f) return 0;
    uint64_t h = 1469598103934665603ull;
    for (int c; (c = getc(f)) != EOF;) h = (h ^ (uint64_t)c) * 1099511628211ull;
    fclose(f);
    snprintf(out, n, "%016llx", (unsigned long long)h);
    return 1;
}

/* ---- The self-test: selftest.h's cases, through the translator, word for word ---- */

static int selftest(fg_host *h) {
    for (size_t c = 0; c < sizeof fg_selftest / sizeof fg_selftest[0]; c++) {
        const struct fg_selftest_case *t = &fg_selftest[c];
        uint32_t *bufs[FG_SELFTEST_SLOTS] = {0};
        int ok = 1;
        for (uint32_t s = 0; s < t->nslots; s++) {
            if (t->first[s] != s) { bufs[s] = bufs[t->first[s]]; continue; }
            bufs[s] = malloc((t->lens[s] ? t->lens[s] : 1) * 4u);
            if (!bufs[s]) ok = 0;
            else memcpy(bufs[s], t->in[s], t->lens[s] * 4u);
        }
        if (ok) ok = fg_dispatch(h, t->kernel, t->kernel_words, t->ngroups, t->gs, t->nslots, bufs, t->lens, t->bounds, t->nbounds,
                                 NULL) == FG_OK;
        for (uint32_t s = 0; s < t->nslots; s++)
            if (t->first[s] == s) {
                if (ok && memcmp(bufs[s], t->out[s], t->lens[s] * 4u)) ok = 0;
                free(bufs[s]);
            }
        if (!ok) return 0;
    }
    return 1;
}

fg_host *fg_open(const char *only) {
    if (!only) only = getenv("FAHRGPU_BACKEND");
    const char *skip = getenv("FAHRGPU_SELFTEST");
    for (int i = 0; order[i].ops; i++) {
        const fg_ops *ops = order[i].ops;
        if (only && *only ? strcmp(only, ops->name) != 0 : !order[i].chosen) continue;
        void *st = NULL;
        int hw = 0;
        if (ops->open(&st, &hw)) continue;
        fg_host *h = calloc(1, sizeof *h);
        if (!h) { ops->close(st); return NULL; }
        h->ops = ops, h->st = st, h->hw = hw;
        if (skip && !strcmp(skip, "skip")) return h; /* for tests of a backend's dispatches alone */
        /* A device is used only once it passes the self-test, for this driver or OS, host and translator, and with this choice of
           floats; a failure keeps it off until one of them changes. With no translator there is nothing to test or keep. */
        char tid[32], key[1024];
        int v = 0;
        if (translator_id(tid, sizeof tid)) {
            snprintf(key, sizeof key, "selftest|%s|%s|%s|host %s|fgtr %s", ops->name, ops->device_key(st), hw ? "hw" : "int",
                     FG_HOST_VERSION, tid);
            v = fg_cache_get(key);
            if (v < 0) fg_cache_put(key, v = selftest(h));
        }
        if (v == 1) return h;
        fg_close(h);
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

/* Whether a dispatch of ngroups workgroups of gs threads, with shared words of workgroup memory, is within what the device promises. */
static int within(fg_host *h, uint32_t ngroups, uint32_t gs, uint32_t shared) {
    uint32_t mg, mn, ms;
    h->ops->limits(h->st, &mg, &mn, &ms);
    return gs <= mg && ngroups <= mn && shared <= ms;
}

int fg_dispatch_code(fg_host *h, const void *code, size_t code_len, uint32_t ngroups, uint32_t gs, uint32_t nb, uint32_t *const *bufs,
                     const uint32_t *lens, const uint32_t *info, uint32_t ninfo, double *gpu_seconds) {
    if (!within(h, ngroups, gs, 0)) return FG_TOO_LARGE;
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
    /* The kernel's first word is its workgroup memory's size in words. */
    if (!within(h, ngroups, gs, kernel_words ? kernel[0] : 0)) return FG_TOO_LARGE;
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
