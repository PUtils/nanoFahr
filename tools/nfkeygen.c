/* nfkeygen: write N bytes from the OS entropy source, for reverse{}'s key providers.
   Key generation is its own tool, not part of the compiler, so the compiler stays a pure function of its input.
   A key file is its bytes and nothing else, so file("k.key") reads it straight. See docs/design/reverse-runtime.md. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h> /* getentropy, on macOS and modern Linux */

#define CHUNK 256 /* getentropy takes at most 256 bytes at a time */

static int parse_count(const char *s, unsigned long *out)
{
    unsigned long n = 0;
    if (*s == '\0') {
        return 0;
    }
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') {
            return 0;
        }
        if (n > (18446744073709551615UL - (unsigned long)(*p - '0')) / 10UL) {
            return 0; /* overflow */
        }
        n = n * 10UL + (unsigned long)(*p - '0');
    }
    *out = n;
    return 1;
}

int main(int argc, char **argv)
{
    unsigned long count = 0;
    const char *out_path = NULL;
    int i;

    for (i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-o") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "nfkeygen: -o wants a file\n");
                return 2;
            }
            out_path = argv[++i];
        } else if (count == 0 && parse_count(argv[i], &count) && count > 0) {
            /* taken */
        } else {
            fprintf(stderr, "usage: nfkeygen N [-o FILE]   N bytes of key from the OS entropy source\n");
            return 2;
        }
    }
    if (count == 0) {
        fprintf(stderr, "usage: nfkeygen N [-o FILE]   N bytes of key from the OS entropy source\n");
        return 2;
    }

    FILE *out = stdout;
    if (out_path != NULL) {
        out = fopen(out_path, "wb");
        if (out == NULL) {
            fprintf(stderr, "nfkeygen: cannot write %s\n", out_path);
            return 1;
        }
    }

    unsigned char buf[CHUNK];
    unsigned long left = count;
    while (left > 0) {
        size_t want = left < CHUNK ? (size_t)left : CHUNK;
        if (getentropy(buf, want) != 0) {
            fprintf(stderr, "nfkeygen: the OS entropy source failed\n");
            if (out != stdout) {
                fclose(out);
            }
            return 1;
        }
        if (fwrite(buf, 1, want, out) != want) {
            fprintf(stderr, "nfkeygen: write failed\n");
            if (out != stdout) {
                fclose(out);
            }
            return 1;
        }
        left -= want;
    }

    if (out != stdout && fclose(out) != 0) {
        fprintf(stderr, "nfkeygen: write failed\n");
        return 1;
    }
    return 0;
}
