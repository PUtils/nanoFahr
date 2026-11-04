/* The loader. theories/File.v is the specification: the checks in nf_parse run in the
   order parse runs them, and theories/vst/FileLoad.v proves each function against it. */
#include "nf_file.h"

#define NF_FILE_MAGIC 1212237390ULL
#define NF_FILE_VERSION 1ULL
#define NF_HEADER_BYTES 56ULL

static uint64_t nf_le32(const uint8_t *f, uint64_t at)
{
    uint64_t b0 = f[at];
    uint64_t b1 = f[at + 1];
    uint64_t b2 = f[at + 2];
    uint64_t b3 = f[at + 3];
    return b0 + 256 * b1 + 65536 * b2 + 16777216 * b3;
}

static uint64_t nf_le64(const uint8_t *f, uint64_t at)
{
    uint64_t lo = nf_le32(f, at);
    uint64_t hi = nf_le32(f, at + 4);
    return lo + 4294967296ULL * hi;
}

static uint64_t nf_cap_at(const uint8_t *f, uint64_t k)
{
    uint64_t r = nf_le32(f, NF_HEADER_BYTES + 4 * k);
    return r;
}

static int nf_caps_sorted(const uint8_t *f, uint64_t count)
{
    uint64_t i = 1;
    while (i < count) {
        uint64_t a = nf_cap_at(f, i - 1);
        uint64_t b = nf_cap_at(f, i);
        if (a >= b) {
            return 0;
        }
        i = i + 1;
    }
    return 1;
}

int nf_parse(const uint8_t *file, uint64_t len, const nf_limits *lim, nf_image *out)
{
    uint64_t word;
    uint64_t n;
    uint64_t m;
    uint64_t io;
    uint64_t c;
    uint64_t d;
    uint64_t o;
    uint64_t limit;
    uint64_t body;
    uint64_t rest;
    int sorted;

    if (len < NF_HEADER_BYTES) {
        return NF_FILE_TRUNCATED;
    }
    word = nf_le32(file, 0);
    if (word != NF_FILE_MAGIC) {
        return NF_FILE_BAD_MAGIC;
    }
    word = nf_le32(file, 4);
    if (word != NF_FILE_VERSION) {
        return NF_FILE_BAD_VERSION;
    }
    n = nf_le64(file, 8);
    m = nf_le64(file, 16);
    io = nf_le64(file, 24);
    c = nf_le64(file, 32);
    d = nf_le64(file, 40);
    limit = lim->max_code;
    if (limit < n) {
        return NF_FILE_TOO_LARGE;
    }
    limit = lim->max_mem;
    if (limit < m) {
        return NF_FILE_TOO_LARGE;
    }
    limit = lim->max_io;
    if (limit < io) {
        return NF_FILE_TOO_LARGE;
    }
    limit = lim->max_caps;
    if (limit < c) {
        return NF_FILE_TOO_LARGE;
    }
    if (m < d) {
        return NF_FILE_BAD_DATA;
    }
    /* Each comparison divides rather than multiplies, so a hostile size cannot wrap. */
    body = len - NF_HEADER_BYTES;
    if (body / 4 < c) {
        return NF_FILE_BAD_LENGTH;
    }
    rest = body - 4 * c;
    if (rest / 8 < n) {
        return NF_FILE_BAD_LENGTH;
    }
    if (d != rest - 8 * n) {
        return NF_FILE_BAD_LENGTH;
    }
    sorted = nf_caps_sorted(file, c);
    if (!sorted) {
        return NF_FILE_BAD_CAPS;
    }
    o = nf_le64(file, 48);
    limit = lim->allow_modules;
    if ((o & limit) != o) {
        return NF_FILE_BAD_MODULES;
    }
    out->code_len = n;
    out->mem_size = m;
    out->io_cap = io;
    out->cap_count = c;
    out->data_len = d;
    out->code_off = NF_HEADER_BYTES + 4 * c;
    out->data_off = NF_HEADER_BYTES + 4 * c + 8 * n;
    out->modules = o;
    return NF_FILE_OK;
}

int nf_grant(const uint8_t *file, const nf_image *img, const uint8_t *allow,
             uint8_t *granted, uint64_t table_len)
{
    uint64_t count = img->cap_count;
    uint64_t i = 0;
    while (i < count) {
        uint64_t cap = nf_cap_at(file, i);
        uint8_t held;
        if (cap >= table_len) {
            return NF_FILE_DENIED;
        }
        held = allow[cap];
        if (held == 0) {
            return NF_FILE_DENIED;
        }
        i = i + 1;
    }
    i = 0;
    while (i < table_len) {
        granted[i] = 0;
        i = i + 1;
    }
    i = 0;
    while (i < count) {
        uint64_t cap = nf_cap_at(file, i);
        granted[cap] = 1;
        i = i + 1;
    }
    return NF_FILE_OK;
}

void nf_init_mem(const uint8_t *file, const nf_image *img, uint8_t *mem)
{
    uint64_t data_len = img->data_len;
    uint64_t data_off = img->data_off;
    uint64_t mem_size = img->mem_size;
    uint64_t i = 0;
    while (i < data_len) {
        uint8_t b = file[data_off + i];
        mem[i] = b;
        i = i + 1;
    }
    while (i < mem_size) {
        mem[i] = 0;
        i = i + 1;
    }
}
