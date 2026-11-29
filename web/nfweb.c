/* The runner for a web page: hol/vm/nfrun.pnk's main, in C, around web/nf_vm.c, built as a WebAssembly module with no C library.
   It loads a .nfb file as nfrun.pnk does, with the parse of tools/nf_file.c, then runs it in slices, so the page stays responsive and a
   host call can ask to wait for the next frame. Nothing here is proved: TRUST.md says what is tested and what is trusted.

   The module imports three functions from the page, "env" in WebAssembly terms:

     nfw_host(cap, a0, a1)                                  a word call; returns the answer
     nfw_hostio(cap, arg, buf, in_len, out_limit, out_len)  a byte call: the input is the first in_len bytes of buf, the output goes
                                                            to the start of buf, and its length to *out_len; returns the answer
     nfw_done(kind, x, y, pc)                               how it ended, as nfrun.pnk's @done: 0, the status, the halt value and
                                                            the pc after a run; 1 and the reason for a refusal; 2 if it does not fit

   and exports nfw_buffer, nfw_start, nfw_run and nfw_pause, below. A host call may call nfw_pause, and nothing else. */
#include "nf_vm.h"
#include "nf_file.h"

#define NFW_TABLE_LEN 16
#define NFW_HEADER_BYTES 56

#ifdef __wasm__
#define NFW_IMPORT(name) __attribute__((import_module("env"), import_name(#name)))
#define NFW_EXPORT(name) __attribute__((export_name(#name)))
#else
#define NFW_IMPORT(name)
#define NFW_EXPORT(name)
#endif

NFW_IMPORT(nfw_host) uint64_t nfw_host(uint32_t cap, uint64_t a0, uint64_t a1);
NFW_IMPORT(nfw_hostio) uint64_t nfw_hostio(uint32_t cap, uint64_t arg, uint8_t *buf, uint64_t in_len, uint64_t out_limit,
                                           uint64_t *out_len);
NFW_IMPORT(nfw_done) void nfw_done(uint32_t kind, uint64_t x, uint64_t y, uint64_t pc);

static nf_prog prog;
static nf_state state;
static uint8_t *granted;
static int paused;
static int running;

#ifdef __wasm__
extern unsigned char __heap_base;
static uintptr_t heap_next;

/* memset
 *
 *   void *memset(void *p, int v, unsigned long n);
 *
 * For the code clang generates: there is no C library.
 *
 * Parameters
 *   p - where
 *   v - the byte
 *   n - how many
 *
 * Return value
 *   p.
 */
void *memset(void *p, int v, unsigned long n)
{
    unsigned char *b = p;
    unsigned long i;
    for (i = 0; i < n; i = i + 1) {
        b[i] = (unsigned char)v;
    }
    return p;
}

/* memcpy
 *
 *   void *memcpy(void *to, const void *from, unsigned long n);
 *
 * For the code clang generates: there is no C library.
 *
 * Parameters
 *   to   - where
 *   from - what
 *   n    - how many bytes, the two not overlapping
 *
 * Return value
 *   to.
 */
void *memcpy(void *to, const void *from, unsigned long n)
{
    unsigned char *t = to;
    const unsigned char *f = from;
    unsigned long i;
    for (i = 0; i < n; i = i + 1) {
        t[i] = f[i];
    }
    return to;
}

/* take
 *
 *   static uint8_t *take(uint64_t n);
 *
 * Bytes from the module's memory, growing it as needed. They are never given back: a page runs one program.
 *
 * Parameters
 *   n - how many
 *
 * Return value
 *   8-aligned bytes, not cleared, or 0 if the memory cannot grow that far.
 */
static uint8_t *take(uint64_t n)
{
    uintptr_t at;
    uint64_t end;
    uint64_t have;
    if (heap_next == 0) {
        heap_next = ((uintptr_t)&__heap_base + 7) / 8 * 8;
    }
    at = heap_next;
    end = (uint64_t)at + (n + 7) / 8 * 8;
    have = (uint64_t)__builtin_wasm_memory_size(0) * 65536;
    if (end > 0xFFFF0000ULL) {
        return 0;
    }
    if (end > have) {
        uint64_t pages = (end - have + 65535) / 65536;
        if (__builtin_wasm_memory_grow(0, (unsigned long)pages) == (unsigned long)-1) {
            return 0;
        }
    }
    heap_next = (uintptr_t)end;
    return (uint8_t *)at;
}
#else
#include <stdlib.h>

/* take
 *
 *   static uint8_t *take(uint64_t n);
 *
 * Bytes for the native test build, which runs one file per process.
 *
 * Parameters
 *   n - how many
 *
 * Return value
 *   The bytes, not cleared, or 0.
 */
static uint8_t *take(uint64_t n)
{
    if (n > (uint64_t)(size_t)-1 - 8) {
        return 0;
    }
    return malloc((size_t)n + 8);
}
#endif

/* host
 *
 *   static uint64_t host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1);
 *
 * The VM's word call, passed to the page.
 *
 * Parameters
 *   ctx    - unused
 *   cap    - the capability
 *   a0, a1 - the arguments
 *
 * Return value
 *   The page's answer.
 */
static uint64_t host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1)
{
    (void)ctx;
    return nfw_host(cap, a0, a1);
}

/* host_io
 *
 *   static uint64_t host_io(void *ctx, uint32_t cap, uint64_t arg, uint8_t *buf, uint64_t in_len, uint64_t out_limit, uint64_t *out_len);
 *
 * The VM's byte call, passed to the page. The VM checks *out_len against out_limit afterwards.
 *
 * Parameters
 *   ctx       - unused
 *   cap       - the capability
 *   arg       - the argument
 *   buf       - the I/O buffer
 *   in_len    - the input's length
 *   out_limit - the most the output may be
 *   out_len   - receives the output's length
 *
 * Return value
 *   The page's answer.
 */
static uint64_t host_io(void *ctx, uint32_t cap, uint64_t arg, uint8_t *buf, uint64_t in_len, uint64_t out_limit, uint64_t *out_len)
{
    (void)ctx;
    *out_len = 0;
    return nfw_hostio(cap, arg, buf, in_len, out_limit, out_len);
}

/* finish
 *
 *   static void finish(void);
 *
 * Reports how the run ended, as nfrun.pnk does: the halt value only for a halt.
 *
 * Parameters
 *   None.
 *
 * Return value
 *   None.
 */
static void finish(void)
{
    uint64_t hv = 0;
    running = 0;
    if (state.status == NF_HALTED) {
        hv = state.halt_code;
    }
    nfw_done(0, state.status, hv, state.pc);
}

/* nfw_buffer
 *
 *   uint8_t *nfw_buffer(uint64_t len);
 *
 * Room for the file, which the page copies in before nfw_start.
 *
 * Parameters
 *   len - the file's length
 *
 * Return value
 *   Where to copy it, or 0 if it does not fit.
 */
NFW_EXPORT(nfw_buffer) uint8_t *nfw_buffer(uint64_t len)
{
    return take(len);
}

/* nfw_start
 *
 *   int nfw_start(const uint8_t *file, uint64_t len, uint64_t fuel, const uint8_t *allow, uint64_t allow_len, const uint64_t *limits);
 *
 * Loads a file as nfrun.pnk's main does: parses it against the limits, checks that it fits, grants what it requests if all of it is
 * allowed, lays out its memory, the data then zeros, and sets the registers to zero and the pc to 0. If it cannot run, reports why
 * through nfw_done, in the order nfrun.pnk checks.
 *
 * Parameters
 *   file      - the file, which must stay unchanged until the run ends
 *   len       - its length
 *   fuel      - the fuel; all ones runs until the program stops
 *   allow     - allow_len bytes, nonzero for each capability offered, as nfrun.pnk's @allow; unchanged until the run ends
 *   allow_len - their length
 *   limits    - max_code, max_mem, max_io, max_caps and allow_modules, as nfrun.pnk's @args, or 0 for those of microFahr's runner
 *
 * Return value
 *   1 if it is ready to run, 0 if it was reported.
 */
NFW_EXPORT(nfw_start) int nfw_start(const uint8_t *file, uint64_t len, uint64_t fuel, const uint8_t *allow, uint64_t allow_len,
                                    const uint64_t *limits)
{
    nf_limits lim;
    nf_image img;
    uint64_t i;
    int r;
    running = 0;
    paused = 0;
    if (limits != 0) {
        lim.max_code = limits[0];
        lim.max_mem = limits[1];
        lim.max_io = limits[2];
        lim.max_caps = limits[3];
        lim.allow_modules = limits[4];
    } else {
        lim.max_code = ~0ULL;
        lim.max_mem = 1ULL << 32;
        lim.max_io = 1ULL << 32;
        lim.max_caps = NFW_TABLE_LEN;
        lim.allow_modules = NF_MODULES_BUILT;
    }
    r = nf_parse(file, len, &lim, &img);
    if (r != NF_FILE_OK) {
        nfw_done(1, (uint64_t)r, 0, 0);
        return 0;
    }
    if (img.io_cap >= (1ULL << 32) || img.mem_size >= (1ULL << 56)) {
        nfw_done(2, 0, 0, 0);
        return 0;
    }
    prog.mem = take(img.mem_size);
    prog.io_buf = take(img.io_cap);
    granted = take(allow_len);
    if (prog.mem == 0 || prog.io_buf == 0 || granted == 0) {
        nfw_done(2, 0, 0, 0);
        return 0;
    }
    /* As nfrun.pnk's grant: every capability requested must be offered, or none is granted. */
    for (i = 0; i < img.cap_count; i = i + 1) {
        const uint8_t *p = file + NFW_HEADER_BYTES + 4 * i;
        uint64_t cap = (uint64_t)p[0] | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24);
        if (cap >= allow_len || allow[cap] == 0) {
            nfw_done(1, 8, 0, 0);
            return 0;
        }
    }
    for (i = 0; i < allow_len; i = i + 1) {
        granted[i] = 0;
    }
    for (i = 0; i < img.cap_count; i = i + 1) {
        const uint8_t *p = file + NFW_HEADER_BYTES + 4 * i;
        uint64_t cap = (uint64_t)p[0] | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24);
        granted[cap] = 1;
    }
    for (i = 0; i < img.data_len; i = i + 1) {
        prog.mem[i] = file[img.data_off + i];
    }
    for (i = img.data_len; i < img.mem_size; i = i + 1) {
        prog.mem[i] = 0;
    }
    prog.code = file + img.code_off;
    prog.code_len = img.code_len;
    prog.mem_size = img.mem_size;
    prog.granted = granted;
    prog.granted_len = allow_len;
    prog.host = host;
    prog.host_ctx = 0;
    prog.host_io = host_io;
    prog.io_cap = img.io_cap;
    prog.modules = img.modules;
    for (i = 0; i < NF_NUM_REGS; i = i + 1) {
        state.regs[i] = 0;
    }
    state.pc = 0;
    state.fuel = fuel;
    state.halt_code = 0;
    state.status = NF_RUNNING;
    running = 1;
    return 1;
}

/* nfw_run
 *
 *   int nfw_run(uint64_t steps);
 *
 * Runs up to steps instructions, fewer if the program stops or a host call asks to pause. Fuel is the program's, and slices do not
 * touch it, so a run in slices ends as a run in one.
 *
 * Parameters
 *   steps - the most to run
 *
 * Return value
 *   1 while the program can go on, 0 once it has stopped and been reported, or was never started.
 */
NFW_EXPORT(nfw_run) int nfw_run(uint64_t steps)
{
    uint64_t n = 0;
    if (!running) {
        return 0;
    }
    paused = 0;
    while (state.status == NF_RUNNING && n < steps && !paused) {
        nf_step(&prog, &state);
        n = n + 1;
    }
    if (state.status != NF_RUNNING) {
        finish();
        return 0;
    }
    return 1;
}

/* nfw_pause
 *
 *   void nfw_pause(void);
 *
 * Called by a host call: nfw_run returns after the instruction that made it, as when a window waits for its next frame.
 *
 * Parameters
 *   None.
 *
 * Return value
 *   None.
 */
NFW_EXPORT(nfw_pause) void nfw_pause(void)
{
    paused = 1;
}

/* nfw_state
 *
 *   const nf_state *nfw_state(void);
 *
 * The registers, pc, fuel and status, for the tests.
 *
 * Parameters
 *   None.
 *
 * Return value
 *   The state.
 */
NFW_EXPORT(nfw_state) const nf_state *nfw_state(void)
{
    return &state;
}

/* nfw_memory
 *
 *   const uint8_t *nfw_memory(void);
 *
 * The program's memory, for the tests.
 *
 * Parameters
 *   None.
 *
 * Return value
 *   Its first byte.
 */
NFW_EXPORT(nfw_memory) const uint8_t *nfw_memory(void)
{
    return prog.mem;
}
