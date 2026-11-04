/* Runs a .nfb file. A small host, and the worked example of loading a file: see main.

   Capabilities it can provide, and only when --allow names them:
     1  hostio: write the input bytes to stdout. Returns how many were written.
     2  hostio: read up to the output limit from stdin. Returns how many were read.

   Exit status is the program's halt code, modulo 256. If it does not halt, a message goes
   to stderr and the status is 125 for a refused file and 126 for a trap or running out of
   fuel. Status 2 means a problem with the command line or the file system. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_vm.h"
#include "nf_file.h"

#define TABLE_LEN 16
#define MAX_FILE (64ULL << 20)
#define DEFAULT_MAX_MEM (64ULL << 20)
#define DEFAULT_MAX_IO (64ULL << 10)
#define DEFAULT_FUEL 1000000000ULL

static uint64_t word_host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1)
{
    (void)ctx;
    (void)cap;
    (void)a0;
    (void)a1;
    return 0;
}

static uint64_t byte_host(void *ctx, uint32_t cap, uint64_t arg, uint8_t *buf,
                          uint64_t in_len, uint64_t out_limit, uint64_t *out_len)
{
    (void)ctx;
    (void)arg;
    *out_len = 0;
    if (cap == 1) {
        size_t n = fwrite(buf, 1, (size_t)in_len, stdout);
        fflush(stdout);
        return (uint64_t)n;
    }
    if (cap == 2) {
        size_t n = fread(buf, 1, (size_t)out_limit, stdin);
        *out_len = (uint64_t)n;
        return (uint64_t)n;
    }
    return 0;
}

static const char *parse_error(int r)
{
    switch (r) {
    case NF_FILE_TRUNCATED: return "shorter than a header";
    case NF_FILE_BAD_MAGIC: return "not a .nfb file";
    case NF_FILE_BAD_VERSION: return "a version this build cannot run";
    case NF_FILE_TOO_LARGE: return "asks for more than the limits allow";
    case NF_FILE_BAD_DATA: return "more data than memory";
    case NF_FILE_BAD_LENGTH: return "its sections do not fill the file exactly";
    case NF_FILE_BAD_MODULES: return "it needs a module this host does not offer";
    case NF_FILE_BAD_CAPS: return "its capabilities are not strictly increasing";
    default: return "unknown error";
    }
}

static const char *status_name(uint32_t s)
{
    switch (s) {
    case NF_TRAP_BAD_PC: return "jump outside the code";
    case NF_TRAP_ILLEGAL: return "illegal instruction";
    case NF_TRAP_MEM_FAULT: return "memory access out of bounds";
    case NF_TRAP_DIV_ZERO: return "division by zero";
    case NF_TRAP_BAD_CAP: return "capability not held";
    case NF_OUT_OF_FUEL: return "out of fuel";
    case NF_TRAP_IO_TOO_LARGE: return "transfer larger than the I/O buffer";
    case NF_TRAP_HOST_FAULT: return "host fault";
    default: return "unknown status";
    }
}

/* Numbers from the command line are refused if they are not exactly a number. */
static int parse_u64(const char *s, uint64_t *out)
{
    uint64_t v = 0;
    if (*s == 0) {
        return 0;
    }
    while (*s != 0) {
        uint64_t d;
        if (*s < '0' || *s > '9') {
            return 0;
        }
        d = (uint64_t)(*s - '0');
        if (v > (0xffffffffffffffffULL - d) / 10) {
            return 0;
        }
        v = v * 10 + d;
        s = s + 1;
    }
    *out = v;
    return 1;
}

static uint8_t *read_file(const char *path, uint64_t *len)
{
    FILE *f = fopen(path, "rb");
    uint8_t *bytes;
    size_t n;
    if (f == NULL) {
        perror(path);
        return NULL;
    }
    /* One byte over the limit, so a file that is too large is noticed. */
    bytes = malloc((size_t)MAX_FILE + 1);
    if (bytes == NULL) {
        fprintf(stderr, "%s: out of memory\n", path);
        fclose(f);
        return NULL;
    }
    n = fread(bytes, 1, (size_t)MAX_FILE + 1, f);
    if (ferror(f) || n > MAX_FILE) {
        fprintf(stderr, "%s: cannot read it, or it is larger than %llu bytes\n", path,
                (unsigned long long)MAX_FILE);
        fclose(f);
        free(bytes);
        return NULL;
    }
    fclose(f);
    *len = (uint64_t)n;
    return bytes;
}

static int usage(void)
{
    fprintf(stderr, "usage: nfrun [--allow CAP]... [--fuel N] [--max-mem BYTES] [--max-io BYTES] file.nfb\n");
    return 2;
}

int main(int argc, char **argv)
{
    uint8_t allow[TABLE_LEN];
    uint8_t granted[TABLE_LEN];
    uint64_t fuel = DEFAULT_FUEL;
    const char *path = NULL;
    nf_limits lim;
    nf_image img;
    nf_prog p;
    nf_state s;
    uint8_t *file;
    uint64_t len;
    int r;
    int i;

    memset(allow, 0, sizeof(allow));
    lim.max_code = 0xffffffffffffffffULL;
    lim.max_mem = DEFAULT_MAX_MEM;
    lim.max_io = DEFAULT_MAX_IO;
    lim.max_caps = TABLE_LEN;
    lim.allow_modules = NF_MODULES_BUILT;
    for (i = 1; i < argc; i = i + 1) {
        uint64_t v;
        if (strcmp(argv[i], "--allow") == 0 || strcmp(argv[i], "--fuel") == 0 ||
            strcmp(argv[i], "--max-mem") == 0 || strcmp(argv[i], "--max-io") == 0) {
            if (i + 1 >= argc || !parse_u64(argv[i + 1], &v)) {
                return usage();
            }
            if (strcmp(argv[i], "--allow") == 0) {
                if (v >= TABLE_LEN) {
                    fprintf(stderr, "--allow: capabilities stop at %d\n", TABLE_LEN - 1);
                    return 2;
                }
                allow[v] = 1;
            } else if (strcmp(argv[i], "--fuel") == 0) {
                fuel = v;
            } else if (strcmp(argv[i], "--max-mem") == 0) {
                lim.max_mem = v;
            } else {
                lim.max_io = v;
            }
            i = i + 1;
        } else if (path == NULL && argv[i][0] != '-') {
            path = argv[i];
        } else {
            return usage();
        }
    }
    if (path == NULL) {
        return usage();
    }
    file = read_file(path, &len);
    if (file == NULL) {
        return 2;
    }

    /* Loading: the steps nf_file.h describes. */
    r = nf_parse(file, len, &lim, &img);
    if (r != NF_FILE_OK) {
        fprintf(stderr, "%s: refused: %s\n", path, parse_error(r));
        return 125;
    }
    r = nf_grant(file, &img, allow, granted, TABLE_LEN);
    if (r != NF_FILE_OK) {
        fprintf(stderr, "%s: refused: it requests a capability that was not allowed\n", path);
        return 125;
    }
    p.code = file + img.code_off;
    p.code_len = img.code_len;
    p.mem = img.mem_size != 0 ? malloc((size_t)img.mem_size) : NULL;
    p.mem_size = img.mem_size;
    p.granted = granted;
    p.granted_len = TABLE_LEN;
    p.host = word_host;
    p.host_ctx = NULL;
    p.host_io = byte_host;
    p.io_buf = img.io_cap != 0 ? malloc((size_t)img.io_cap) : NULL;
    p.io_cap = img.io_cap;
    p.modules = img.modules;
    if ((img.mem_size != 0 && p.mem == NULL) || (img.io_cap != 0 && p.io_buf == NULL)) {
        fprintf(stderr, "%s: out of memory\n", path);
        return 2;
    }
    nf_init_mem(file, &img, p.mem);
    for (i = 0; i < NF_NUM_REGS; i = i + 1) {
        s.regs[i] = 0;
    }
    s.pc = 0;
    s.fuel = fuel;
    s.halt_code = 0;
    s.status = NF_RUNNING;
    r = nf_check(&p, &s);
    if (r != NF_CHECK_OK) {
        fprintf(stderr, "%s: the startup check refused this layout: %d\n", path, r);
        return 2;
    }

    while (s.status == NF_RUNNING) {
        nf_step(&p, &s);
    }
    if (s.status == NF_HALTED) {
        return (int)(s.halt_code & 255);
    }
    fprintf(stderr, "%s: stopped at instruction %llu: %s\n", path, (unsigned long long)s.pc,
            status_name(s.status));
    return 126;
}
