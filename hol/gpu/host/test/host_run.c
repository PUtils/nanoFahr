/* The host as a runner for the backend tests (hol/gpu/backend/test): reads metal_run's jobs on standard input, one a line ("code gs
   ngroups nbuffers reps", then each buffer and the info words as a count and hex words), dispatches each through fg_dispatch_code, and
   prints the buffers and the GPU's time as metal_run does. Before the jobs it prints, on standard error, the backend, its language and
   whether its code is to use the GPU's own floats. Test code only. */
#include "../fahrgpu_host.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *slurp(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *b = malloc((size_t)n + 1);
    if (b && fread(b, 1, (size_t)n, f) != (size_t)n) { free(b); b = NULL; }
    fclose(f);
    if (b) b[n] = 0, *len = (size_t)n;
    return b;
}

int main(int argc, char **argv) {
    /* host_run [backend] [--info]: the backend, if named, is the only one tried; --info stops after the first line. */
    const char *only = NULL;
    int info_only = 0;
    for (int i = 1; i < argc; i++)
        if (!strcmp(argv[i], "--info")) info_only = 1;
        else only = argv[i];
    /* The runner tests a backend's dispatches of code already written, so it skips the self-test, which needs the translator. */
#ifdef _WIN32
    if (!getenv("FAHRGPU_SELFTEST")) _putenv_s("FAHRGPU_SELFTEST", "skip");
#else
    setenv("FAHRGPU_SELFTEST", "skip", 0);
#endif
    fg_host *h = fg_open(only);
    if (!h) { fprintf(stderr, "no backend\n"); return 2; }
    static const char *lang[] = {"msl", "spirv", "wgsl", "hlsl"};
    fprintf(stderr, "backend %s, %s, %s floats\n", fg_backend(h), lang[fg_language(h)], fg_hw_floats(h) ? "hardware" : "integer");
    if (info_only) { fg_close(h); return 0; }
    static char line[1 << 24];
    while (fgets(line, sizeof line, stdin)) {
        char *tok = strtok(line, " \n");
        if (!tok) continue;
        size_t code_len;
        char *code = slurp(tok, &code_len);
        unsigned gs = (unsigned)strtoul(strtok(NULL, " \n"), NULL, 10), ng = (unsigned)strtoul(strtok(NULL, " \n"), NULL, 10);
        unsigned nb = (unsigned)strtoul(strtok(NULL, " \n"), NULL, 10), reps = (unsigned)strtoul(strtok(NULL, " \n"), NULL, 10);
        uint32_t **bufs = calloc(nb + 1, sizeof *bufs), **init = calloc(nb + 1, sizeof *init), *lens = calloc(nb + 1, 4);
        unsigned *first = calloc(nb + 1, sizeof *first);
        for (unsigned b = 0; b <= nb; b++) {
            char *w = strtok(NULL, " \n");
            first[b] = b;
            if (w[0] == '=') { /* the same buffer as an earlier slot */
                first[b] = (unsigned)strtoul(w + 1, NULL, 10);
                lens[b] = lens[first[b]], bufs[b] = bufs[first[b]], init[b] = init[first[b]];
                continue;
            }
            lens[b] = (uint32_t)strtoul(w, NULL, 10);
            bufs[b] = calloc(lens[b] + 1, 4), init[b] = calloc(lens[b] + 1, 4);
            for (uint32_t j = 0; j < lens[b]; j++) init[b][j] = (uint32_t)strtoul(strtok(NULL, " \n"), NULL, 16);
        }
        double total = 0;
        int r = code ? 0 : FG_REFUSED;
        for (unsigned k = 0; k < reps && !r; k++) {
            for (unsigned b = 0; b < nb; b++) memcpy(bufs[b], init[b], lens[b] * 4);  /* an alias copies the same words again */
            double t = 0;
            r = fg_dispatch_code(h, code, code_len, ng, gs, nb, bufs, lens, init[nb], lens[nb], &t);
            total += t;
        }
        if (r) printf("error %d\n", r);
        else {
            for (unsigned b = 0; b < nb; b++) {
                for (uint32_t j = 0; j < lens[b]; j++) printf("%x ", bufs[b][j]);
                printf("|%s", b + 1 < nb ? " " : "");
            }
            printf("\n");
        }
        printf("time %g\n", reps ? total / reps : 0.0);
        fflush(stdout);
        for (unsigned b = 0; b <= nb; b++)
            if (first[b] == b) free(bufs[b]), free(init[b]);
        free(bufs), free(init), free(lens), free(code), free(first);
    }
    fg_close(h);
    return 0;
}
