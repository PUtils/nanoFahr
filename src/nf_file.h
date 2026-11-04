/* Loading a .nfb file. theories/File.v is the specification and defines the format.

   A file is untrusted input. nf_parse accepts it or says why not, without allocating
   and without writing anything but *out. Parsing does not grant anything: a file can
   only request capabilities, and nf_grant holds the request against what the host allows.

   To load a file: nf_parse, nf_grant, allocate img.mem_size bytes of memory and img.io_cap
   bytes of I/O buffer, nf_init_mem, then build an nf_prog with code = file + img.code_off
   code_len = img.code_len and modules = img.modules, and call nf_check. The file must stay unchanged while the
   program runs, and must not overlap the program's memory, I/O buffer or capability table. */
#ifndef NF_FILE_H
#define NF_FILE_H

#include <stdint.h>
#include "nf_vm.h"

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
    NF_FILE_BAD_MODULES = 9  /* needs a module the host does not offer */
};

/* What the host is willing to load. The file's sizes are compared to these before they
   are used for anything. max_mem and max_io are how much the host will allocate. */
typedef struct nf_limits {
    uint64_t max_code;
    uint64_t max_mem;
    uint64_t max_io;
    uint64_t max_caps;
    uint64_t allow_modules; /* NF_MODULE_ bits. NF_MODULES_BUILT is all this build has */
} nf_limits;

typedef struct nf_image {
    uint64_t code_len;   /* in instructions */
    uint64_t mem_size;
    uint64_t io_cap;
    uint64_t cap_count;
    uint64_t data_len;
    uint64_t code_off;   /* where the code starts in the file */
    uint64_t data_off;   /* where the data starts in the file */
    uint64_t modules;    /* the NF_MODULE_ bits it needs */
} nf_image;

/* Returns an NF_FILE_ value. *out is written only on NF_FILE_OK. */
int nf_parse(const uint8_t *file, uint64_t len, const nf_limits *lim, nf_image *out);

/* All or nothing, on a file nf_parse accepted. allow and granted are table_len bytes. If
   every capability the file requests is allowed, granted[c] becomes 1 for exactly those
   and 0 for the rest, and this returns NF_FILE_OK. Otherwise granted is not touched and
   this returns NF_FILE_DENIED. */
int nf_grant(const uint8_t *file, const nf_image *img, const uint8_t *allow,
             uint8_t *granted, uint64_t table_len);

/* On a file nf_parse accepted. mem is img->mem_size bytes: the data section, then zeros. */
void nf_init_mem(const uint8_t *file, const nf_image *img, uint8_t *mem);

#endif
