/* Calls the channel's two FFI functions (fahrgpu_ffi.c) as chan.pnk will, on lines from standard input: "L conf array" calls
   @fg_load, "D conf array" calls @fg_dispatch and prints the array it leaves, each byte array in hex. ffi_check.py packs them as the
   channel does. Test code only. */
#include "../fahrgpu_host.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void fahrgpu_ffi_init(fg_host *h);
void ffifg_load(unsigned char *c, long clen, unsigned char *a, long alen);
void ffifg_dispatch(unsigned char *c, long clen, unsigned char *a, long alen);

static unsigned char *unhex(const char *s, long *n) {
    size_t l = strlen(s);
    unsigned char *b = malloc(l / 2 + 1);
    for (size_t i = 0; i + 1 < l; i += 2) sscanf(s + i, "%2hhx", &b[i / 2]);
    *n = (long)(l / 2);
    return b;
}

int main(int argc, char **argv) {
    fg_host *h = fg_open(argc > 1 ? argv[1] : NULL);
    if (!h) { fprintf(stderr, "no backend\n"); return 2; }
    fprintf(stderr, "backend %s, %s floats\n", fg_backend(h), fg_hw_floats(h) ? "hardware" : "integer");
    fahrgpu_ffi_init(h);
    static char line[1 << 25];
    while (fgets(line, sizeof line, stdin)) {
        char *op = strtok(line, " \n"), *cs = strtok(NULL, " \n"), *as = strtok(NULL, " \n");
        if (!op || !cs) continue;
        long cl, al = 0;
        unsigned char *c = unhex(cs, &cl), *a = as ? unhex(as, &al) : malloc(1);
        if (*op == 'L') ffifg_load(c, cl, a, al);
        else {
            ffifg_dispatch(c, cl, a, al);
            for (long i = 0; i < al; i++) printf("%02x", a[i]);
            printf("\n");
            fflush(stdout);
        }
        free(c), free(a);
    }
    fg_close(h);
    return 0;
}
