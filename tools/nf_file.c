/* nfas's check of its own output, as nf_file.h says: parse of hol/fileScript.sml, unverified. */
#include "nf_file.h"

#define NF_FILE_MAGIC 1212237390ULL
#define NF_HEADER_BYTES 56ULL    /* version 1 */
#define NF_HEADER2_BYTES 72ULL   /* version 2: adds region_count and key_count */
#define NF_REGION_BYTES 48ULL    /* start, end, key_slot, tag[16], reserved */
#define NF_KEY_BYTES 24ULL       /* provider, arg_off, arg_len */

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

static uint64_t nf_cap_at(const uint8_t *f, uint64_t header, uint64_t k)
{
    uint64_t r = nf_le32(f, header + 4 * k);
    return r;
}

static int nf_caps_sorted(const uint8_t *f, uint64_t header, uint64_t count)
{
    uint64_t i = 1;
    while (i < count) {
        uint64_t a = nf_cap_at(f, header, i - 1);
        uint64_t b = nf_cap_at(f, header, i);
        if (a >= b) {
            return 0;
        }
        i = i + 1;
    }
    return 1;
}

/* Version 2: the region section is sorted, non-overlapping, inside the code, each with a key
   slot that exists and a zero reserved field; each key's argument lies inside the data. */
static int nf_regions_ok(const uint8_t *f, uint64_t region_off, uint64_t rc, uint64_t key_off,
                         uint64_t kc, uint64_t code_len, uint64_t data_len)
{
    uint64_t i;
    uint64_t prev_end = 0;
    for (i = 0; i < rc; i = i + 1) {
        uint64_t base = region_off + NF_REGION_BYTES * i;
        uint64_t start = nf_le64(f, base);
        uint64_t end = nf_le64(f, base + 8);
        uint64_t key_slot = nf_le64(f, base + 16);
        uint64_t reserved = nf_le64(f, base + 40);
        if (reserved != 0) {
            return 0;
        }
        if (start >= end || end > code_len) {
            return 0;
        }
        if (start < prev_end) {   /* unsorted or overlapping with the one before */
            return 0;
        }
        if (key_slot >= kc) {
            return 0;
        }
        prev_end = end;
    }
    for (i = 0; i < kc; i = i + 1) {
        uint64_t base = key_off + NF_KEY_BYTES * i;
        uint64_t arg_off = nf_le64(f, base + 8);
        uint64_t arg_len = nf_le64(f, base + 16);
        /* Divide-not-multiply style: compare against what is left, so no sum can wrap. */
        if (arg_off > data_len || arg_len > data_len - arg_off) {
            return 0;
        }
    }
    return 1;
}

int nf_parse(const uint8_t *file, uint64_t len, const nf_limits *lim, nf_image *out)
{
    uint64_t word;
    uint64_t version;
    uint64_t header;
    uint64_t n;
    uint64_t m;
    uint64_t io;
    uint64_t c;
    uint64_t d;
    uint64_t o;
    uint64_t rc = 0;
    uint64_t kc = 0;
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
    version = nf_le32(file, 4);
    if (version != 1 && version != 2) {
        return NF_FILE_BAD_VERSION;
    }
    if (version == 2) {
        if (len < NF_HEADER2_BYTES) {
            return NF_FILE_TRUNCATED;
        }
        header = NF_HEADER2_BYTES;
    } else {
        header = NF_HEADER_BYTES;
    }
    n = nf_le64(file, 8);
    m = nf_le64(file, 16);
    io = nf_le64(file, 24);
    c = nf_le64(file, 32);
    d = nf_le64(file, 40);
    if (version == 2) {
        rc = nf_le64(file, 56);
        kc = nf_le64(file, 64);
    }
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
    body = len - header;
    if (body / 4 < c) {
        return NF_FILE_BAD_LENGTH;
    }
    rest = body - 4 * c;
    if (version == 2) {
        if (rest / NF_REGION_BYTES < rc) {
            return NF_FILE_BAD_LENGTH;
        }
        rest = rest - NF_REGION_BYTES * rc;
        if (rest / NF_KEY_BYTES < kc) {
            return NF_FILE_BAD_LENGTH;
        }
        rest = rest - NF_KEY_BYTES * kc;
    }
    if (rest / 8 < n) {
        return NF_FILE_BAD_LENGTH;
    }
    if (d != rest - 8 * n) {
        return NF_FILE_BAD_LENGTH;
    }
    sorted = nf_caps_sorted(file, header, c);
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
    out->modules = o;
    out->version = version;
    out->region_count = rc;
    out->key_count = kc;
    out->region_off = header + 4 * c;
    out->key_off = out->region_off + NF_REGION_BYTES * rc;
    out->code_off = out->key_off + NF_KEY_BYTES * kc;
    out->data_off = out->code_off + 8 * n;
    if (version == 2 && !nf_regions_ok(file, out->region_off, rc, out->key_off, kc, n, d)) {
        return NF_FILE_BAD_REGIONS;
    }
    return NF_FILE_OK;
}
