/* nfas's check of its own output: parse of hol/fileScript.sml, in C. It is not the loader. The loader is hol/vm/nfrun.pnk's parse,
   proved against fileScript.sml; this copy is unverified, and only makes nfas refuse to write a file the loader would refuse.
   tests/asm.py runs what nfas writes through the loader. */
#ifndef NF_FILE_H
#define NF_FILE_H

#include <stdint.h>

enum {
    NF_FILE_OK = 0,
    NF_FILE_TRUNCATED = 1,   /* shorter than a header */
    NF_FILE_BAD_MAGIC = 2,
    NF_FILE_BAD_VERSION = 3,
    NF_FILE_TOO_LARGE = 4,   /* asks for more than the limits allow */
    NF_FILE_BAD_DATA = 5,    /* more data than memory */
    NF_FILE_BAD_LENGTH = 6,  /* the sections do not fill the file exactly */
    NF_FILE_BAD_CAPS = 7,    /* capabilities not strictly increasing */
    NF_FILE_DENIED = 8,      /* requests a capability the host does not allow */
    NF_FILE_BAD_MODULES = 9, /* needs a module the host does not offer */
    NF_FILE_BAD_REGIONS = 10 /* version 2: regions overlap, are unsorted, or point outside the code or key table */
};

/* What the host is willing to load. The file's sizes are compared to these before they
   are used for anything. max_mem and max_io are how much the host will allocate. */
typedef struct nf_limits {
    uint64_t max_code;
    uint64_t max_mem;
    uint64_t max_io;
    uint64_t max_caps;
    uint64_t allow_modules; /* bit 0: the f64 module */
} nf_limits;

typedef struct nf_image {
    uint64_t code_len;   /* in instructions */
    uint64_t mem_size;
    uint64_t io_cap;
    uint64_t cap_count;
    uint64_t data_len;
    uint64_t code_off;   /* where the code starts in the file */
    uint64_t data_off;   /* where the data starts in the file */
    uint64_t modules;    /* the modules it needs, as allow_modules */
    /* Version 2 adds a region section (the reverse{} decrypting runtime). A version-1 file has
       no regions: these are 0 and region_off / key_off equal code_off. */
    uint64_t version;       /* 1 or 2 */
    uint64_t region_count;
    uint64_t key_count;
    uint64_t region_off;    /* where the region section starts (48 bytes each) */
    uint64_t key_off;       /* where the key table starts (24 bytes each) */
} nf_image;

/* Returns an NF_FILE_ value. *out is written only on NF_FILE_OK. */
int nf_parse(const uint8_t *file, uint64_t len, const nf_limits *lim, nf_image *out);

#endif
