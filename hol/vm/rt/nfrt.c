/* The C side of nfrun.pnk: everything the verified program cannot do itself, which is reading the command line and the file, the
   host's two capabilities, and exiting. It moves bytes and decides nothing about the file: nfrun.pnk parses it, grants its
   capabilities and runs it. Usage and exit status are those of the retired C runner, tools/nfrun.c.

   Capabilities it can provide, and only when --allow names them:
     1  hostio: write the input bytes to stdout. Returns how many were written.
     2  hostio: read up to the output limit from stdin. Returns how many were read.

   Exit status is the program's halt code, modulo 256. If it does not halt, a message goes to stderr and the status is 125 for a
   refused file and 126 for a trap or running out of fuel. Status 2 means a problem with the command line or the file system, and 3
   that the file does not fit in the memory this process has. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TABLE_LEN 16
#define MAX_FILE (64ULL << 20)
#define DEFAULT_MAX_MEM (64ULL << 20)
#define DEFAULT_MAX_IO (64ULL << 10)
#define DEFAULT_FUEL 1000000000ULL
#define MODULES_BUILT 1ULL

extern void cml_main(void);
extern void *cml_heap;
extern void *cml_stack;
extern void *cml_stackend;

static uint64_t fuel = DEFAULT_FUEL, max_mem = DEFAULT_MAX_MEM, max_io = DEFAULT_MAX_IO;
static uint8_t allow[TABLE_LEN];
static uint8_t *file;
static uint64_t file_len;
static const char *path;

static void put64(unsigned char *p, uint64_t v) { for (int i = 0; i < 8; i++) p[i] = (unsigned char)(v >> (8 * i)); }
static uint64_t get64(const unsigned char *p) { uint64_t v = 0; for (int i = 7; i >= 0; i--) v = (v << 8) | p[i]; return v; }

/* Each foreign call writes exactly the alen bytes it is given, and no others. */
void ffiargs(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if (alen != 64) { fprintf(stderr, "nfrun: @args given %ld bytes\n", alen); exit(2); }
  put64(a, fuel); put64(a + 8, ~0ULL); put64(a + 16, max_mem); put64(a + 24, max_io); put64(a + 32, TABLE_LEN);
  put64(a + 40, MODULES_BUILT); put64(a + 48, file_len); put64(a + 56, TABLE_LEN);
}

void ffiallow(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if (alen != TABLE_LEN) { fprintf(stderr, "nfrun: @allow given %ld bytes\n", alen); exit(2); }
  memcpy(a, allow, TABLE_LEN);
}

void ffifile(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c; (void)clen;
  if ((uint64_t)alen != file_len) { fprintf(stderr, "nfrun: @file given %ld bytes\n", alen); exit(2); }
  memcpy(a, file, (size_t)file_len);
}

static const char *parse_error(uint64_t r) {
  switch (r) {
  case 1: return "shorter than a header";
  case 2: return "not a .nfb file";
  case 3: return "a version this build cannot run";
  case 4: return "asks for more than the limits allow";
  case 5: return "more data than memory";
  case 6: return "its sections do not fill the file exactly";
  case 7: return "its capabilities are not strictly increasing";
  case 8: return "it requests a capability that was not allowed";
  case 9: return "it needs a module this host does not offer";
  default: return "unknown error";
  }
}

static const char *status_name(uint64_t s) {
  switch (s) {
  case 2: return "jump outside the code";
  case 3: return "illegal instruction";
  case 4: return "memory access out of bounds";
  case 5: return "division by zero";
  case 6: return "capability not held";
  case 7: return "out of fuel";
  case 8: return "transfer larger than the I/O buffer";
  case 9: return "host fault";
  default: return "unknown status";
  }
}

void ffidone(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)a; (void)alen;
  if (clen != 32) { fprintf(stderr, "nfrun: @done given %ld bytes\n", clen); exit(2); }
  uint64_t kind = get64(c), x = get64(c + 8), y = get64(c + 16), pc = get64(c + 24);
  fflush(stdout);
  if (kind == 0 && x == 1) exit((int)(y & 255));
  if (kind == 0) { fprintf(stderr, "%s: stopped at instruction %llu: %s\n", path, (unsigned long long)pc, status_name(x)); exit(126); }
  if (kind == 1) { fprintf(stderr, "%s: refused: %s\n", path, parse_error(x)); exit(125); }
  fprintf(stderr, "%s: does not fit in this process's memory; set CML_HEAP_SIZE, in MiB\n", path);
  exit(3);
}

#ifdef NF_FHE
/* The FHE word capability, CAP_FHE = 13 in the capability registry (docs/design/net.md): a
   trusted, measured TFHE-rs binding (hol/fhe/host, a TRUST.md boundary — NOT proved). It runs the
   real TFHE-rs gate semantics over the proved fheHost lowering — a PIPELINE property, distinct from
   the compile-time lowering proof. The binding is DEPLOYMENT-FAITHFUL: the runner holds only the
   public ServerKey (loaded out-of-band) and has no ClientKey and no decrypt path; secrets ENTER
   pre-encrypted, addressed by an input-slot index (key-holder ciphertexts loaded out-of-band); and
   REVEAL serializes a result ciphertext to an export slot drained out-of-band, never decrypting
   here. Decryption happens only at the separate key-holder, which in v1 is a clearly-marked
   single-machine TEST stand-in (a productized key-holder tool is a roadmap follow-up); this ships
   no key-management tool and demonstrates no distributed deployment. Built only with -DNF_FHE and
   linked against libnf_fhe_host.a; the default runner offers no word capability. */
#define NF_FHE_CAP 13
extern uint64_t nf_fhe_host(uint64_t r1, uint64_t r2);
#endif

/* @host: the capability, r1 and r2 in, the answer out. The default runner offers no word
   capabilities; a -DNF_FHE build serves the FHE capability and no other. */
void ffihost(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (alen != 8) exit(2);
#ifdef NF_FHE
  if (clen >= 24) {
    uint64_t cap = get64(c), r1 = get64(c + 8), r2 = get64(c + 16);
    if (cap == NF_FHE_CAP) { put64(a, nf_fhe_host(r1, r2)); return; }
  }
#else
  (void)c; (void)clen;
#endif
  put64(a, 0);
}

/* @hostio: the capability, the argument, the output limit and the input bytes in; the answer, a length, and that many bytes out. */
void ffihostio(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (clen < 24 || alen < 16) exit(2);
  uint64_t cap = get64(c), lim = get64(c + 16), in_len = (uint64_t)clen - 24;
  uint64_t ret = 0, n = 0;
  if ((uint64_t)alen - 16 < lim) exit(2);
  if (cap == 1) {
    ret = (uint64_t)fwrite(c + 24, 1, (size_t)in_len, stdout);
    fflush(stdout);
  } else if (cap == 2) {
    n = (uint64_t)fread(a + 16, 1, (size_t)lim, stdin);
    ret = n;
  }
  put64(a, ret);
  put64(a + 8, n);
}

void cml_exit(int arg) {
  if (arg != 0) fprintf(stderr, "nfrun: the CakeML runtime stopped with code %d\n", arg);
  exit(arg == 0 ? 0 : 3);
}

void cml_err(int arg) { cml_exit(arg); }

/* The x86-64 export calls this once before running its code, to flush the instruction cache. x86-64 keeps its
   instruction cache coherent with memory, so there is nothing to do. */
void cml_clear(void) {}

static int parse_u64(const char *s, uint64_t *out) {
  uint64_t v = 0;
  if (*s == 0) return 0;
  for (; *s != 0; s++) {
    if (*s < '0' || *s > '9') return 0;
    uint64_t d = (uint64_t)(*s - '0');
    if (v > (~0ULL - d) / 10) return 0;
    v = v * 10 + d;
  }
  *out = v;
  return 1;
}

static int usage(void) {
  fprintf(stderr, "usage: nfrun [--allow CAP]... [--fuel N] [--max-mem BYTES] [--max-io BYTES] file.nfb\n");
  return 2;
}

int main(int argc, char **argv) {
  for (int i = 1; i < argc; i++) {
    uint64_t v;
    if (!strcmp(argv[i], "--allow") || !strcmp(argv[i], "--fuel") || !strcmp(argv[i], "--max-mem") || !strcmp(argv[i], "--max-io")) {
      if (i + 1 >= argc || !parse_u64(argv[i + 1], &v)) return usage();
      if (!strcmp(argv[i], "--allow")) {
        if (v >= TABLE_LEN) { fprintf(stderr, "--allow: capabilities stop at %d\n", TABLE_LEN - 1); return 2; }
        allow[v] = 1;
      } else if (!strcmp(argv[i], "--fuel")) fuel = v;
      else if (!strcmp(argv[i], "--max-mem")) max_mem = v;
      else max_io = v;
      i++;
    } else if (path == NULL && argv[i][0] != '-') path = argv[i];
    else return usage();
  }
  if (path == NULL) return usage();
  FILE *f = fopen(path, "rb");
  if (f == NULL) { perror(path); return 2; }
  file = malloc((size_t)MAX_FILE + 1);
  if (file == NULL) { fprintf(stderr, "%s: out of memory\n", path); return 2; }
  size_t n = fread(file, 1, (size_t)MAX_FILE + 1, f);
  if (ferror(f) || n > MAX_FILE) { fprintf(stderr, "%s: cannot read it, or it is larger than %llu bytes\n", path, MAX_FILE); return 2; }
  fclose(f);
  file_len = n;

  /* The heap is the program's memory: the file, and the instance's memory, with room to spare. */
  unsigned long mib = 1024 * 1024, heap = 1024 * mib, stack = 64 * mib;
  char *env = getenv("CML_HEAP_SIZE");
  if (env != NULL) heap = strtoul(env, NULL, 10) * mib;
  if (heap < mib) { fprintf(stderr, "nfrun: CML_HEAP_SIZE below 1 MiB\n"); return 3; }
  cml_heap = malloc(heap + stack);
  if (cml_heap == NULL) { fprintf(stderr, "nfrun: cannot allocate the heap\n"); return 3; }
  cml_stack = (char *)cml_heap + heap;
  cml_stackend = (char *)cml_stack + stack;
  cml_main();
  fprintf(stderr, "nfrun: the program ended without reporting\n");
  return 3;
}
