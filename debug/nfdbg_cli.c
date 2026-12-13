/* nfdbg CLI: the engine's stdio wire protocol. A front end — the Node DAP adapter, or a person —
   drives the debugger with one text command per line and reads one JSON object per line back. See
   debug/nfdbg-wire.md. It loads a real .nfb (through tools/nf_file.c) and an optional .nfdbg
   sidecar, then exposes the engine (debug/nfdbg.c): forward step/continue/breakpoint/inspect, time
   travel (seek / reverse-step / reverse-continue), and the source level.

   No host is installed, so host/hostio calls answer 0 with no output (and are recorded, so time
   travel stays exact); a real embedder host is an embedding concern, not the CLI's. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nfdbg.h"
#include "nf_file.h"

#define FUEL_DEFAULT 100000000ULL

static const char *status_name(int s) {
    static const char *n[] = { "running", "halted", "bad-pc", "illegal", "mem-fault",
                               "div-zero", "bad-cap", "out-of-fuel", "io-too-large", "host-fault" };
    return (s >= 0 && s < 10) ? n[s] : "unknown";
}

/* print a JSON string literal with the minimal escaping */
static void jstr(const char *s) {
    putchar('"');
    for (; s && *s; s++) {
        unsigned char c = (unsigned char)*s;
        if (c == '"' || c == '\\') { putchar('\\'); putchar(c); }
        else if (c == '\n') { fputs("\\n", stdout); }
        else if (c == '\t') { fputs("\\t", stdout); }
        else if (c < 0x20) { printf("\\u%04x", c); }
        else putchar(c);
    }
    putchar('"');
}

static void emit_state(nfdbg *d) {
    printf("{\"step\":%llu,\"frontier\":%llu,\"pc\":%llu,\"fuel\":%llu,\"status\":%d,\"status_name\":",
           (unsigned long long)nfdbg_step(d), (unsigned long long)nfdbg_frontier(d),
           (unsigned long long)nfdbg_pc(d), (unsigned long long)nfdbg_fuel(d), nfdbg_status(d));
    jstr(status_name(nfdbg_status(d)));
    printf(",\"halt\":%llu}\n", (unsigned long long)nfdbg_halt_code(d));
}

static void emit_regs(nfdbg *d) {
    printf("{\"regs\":[");
    for (unsigned i = 0; i < 16; i++) printf("%s%llu", i ? "," : "", (unsigned long long)nfdbg_reg(d, i));
    printf("]}\n");
}

static void emit_src(nfdbg *d) {
    nfdbg_span sp;
    if (!nfdbg_src(d, &sp)) { printf("{\"src\":null}\n"); return; }
    const char *p = nfdbg_file_path(d, sp.file);
    printf("{\"src\":{\"file\":%d,\"path\":", sp.file);
    jstr(p ? p : "");
    printf(",\"line\":%d,\"col\":%d,\"end_line\":%d,\"end_col\":%d}}\n", sp.line, sp.col, sp.end_line, sp.end_col);
}

static void emit_locals(nfdbg *d) {
    int n = nfdbg_local_count(d);
    printf("{\"locals\":[");
    int first = 1;
    for (int i = 0; i < n; i++) {
        nfdbg_local v;
        if (!nfdbg_local_at(d, i, &v)) continue;
        printf("%s{\"name\":", first ? "" : ",");
        first = 0;
        jstr(v.name);
        printf(",\"type\":");
        jstr(v.type);
        printf(",\"value\":%llu,\"in_reg\":%s,\"reg\":%d}", (unsigned long long)v.value,
               v.in_reg ? "true" : "false", v.reg);
    }
    printf("]}\n");
}

/* load the .nfb at path into a fresh session; NULL and a message on failure */
static nfdbg *load(const char *nfb, const char *sidecar) {
    FILE *f = fopen(nfb, "rb");
    if (!f) { fprintf(stderr, "nfdbg: cannot open %s\n", nfb); return NULL; }
    fseek(f, 0, SEEK_END);
    long len = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (len < 0) { fclose(f); return NULL; }
    uint8_t *buf = malloc((size_t)len ? (size_t)len : 1);
    if (!buf) { fclose(f); return NULL; }
    if (fread(buf, 1, (size_t)len, f) != (size_t)len) { fclose(f); free(buf); return NULL; }
    fclose(f);

    nf_limits lim;
    lim.max_code = lim.max_mem = lim.max_io = lim.max_caps = 0xffffffffffffffffULL;
    lim.allow_modules = 0xffffffffffffffffULL;
    nf_image img;
    int r = nf_parse(buf, (uint64_t)len, &lim, &img);
    if (r != NF_FILE_OK) { fprintf(stderr, "nfdbg: %s is not a valid .nfb (error %d)\n", nfb, r); free(buf); return NULL; }

    uint32_t *caps = NULL;
    if (img.cap_count) {
        caps = malloc(img.cap_count * sizeof *caps);
        if (!caps) { free(buf); return NULL; }
        for (uint64_t i = 0; i < img.cap_count; i++) {
            const uint8_t *p = buf + 56 + 4 * i;
            caps[i] = (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
        }
    }
    nfdbg *d = nfdbg_open(buf + img.code_off, img.code_len, img.mem_size, buf + img.data_off, img.data_len,
                          caps, img.cap_count, img.io_cap, img.modules, FUEL_DEFAULT, 0);
    free(buf);
    free(caps);
    if (!d) { fprintf(stderr, "nfdbg: could not start the VM for %s\n", nfb); return NULL; }
    if (sidecar) {
        int lr = nfdbg_load_debug(d, sidecar);
        if (lr != NFDBG_OK) fprintf(stderr, "nfdbg: debug info %s not loaded (code %d)\n", sidecar, lr);
    }
    return d;
}

int main(int argc, char **argv) {
    if (argc < 2 || argc > 3) {
        fprintf(stderr, "usage: nfdbg program.nfb [program.nfb.nfdbg]\n");
        return 2;
    }
    nfdbg *d = load(argv[1], argc == 3 ? argv[2] : NULL);
    if (!d) return 1;

    /* banner */
    printf("{\"nfdbg\":1,\"has_debug\":%s,\"status_name\":", nfdbg_has_debug(d) ? "true" : "false");
    jstr(status_name(nfdbg_status(d)));
    printf("}\n");
    fflush(stdout);

    char line[8192];
    while (fgets(line, sizeof line, stdin)) {
        char *cmd = strtok(line, " \t\r\n");
        if (!cmd) continue;
        if (!strcmp(cmd, "quit") || !strcmp(cmd, "q")) break;
        else if (!strcmp(cmd, "state")) emit_state(d);
        else if (!strcmp(cmd, "regs")) emit_regs(d);
        else if (!strcmp(cmd, "reg")) {
            char *a = strtok(NULL, " \t\r\n");
            if (!a) { printf("{\"error\":\"reg needs an index\"}\n"); }
            else { unsigned i = (unsigned)strtoul(a, NULL, 0); printf("{\"reg\":%u,\"value\":%llu}\n", i, (unsigned long long)nfdbg_reg(d, i)); }
        }
        else if (!strcmp(cmd, "mem")) {
            char *a = strtok(NULL, " \t\r\n"), *b = strtok(NULL, " \t\r\n");
            if (!a || !b) { printf("{\"error\":\"mem needs addr and len\"}\n"); }
            else {
                uint64_t addr = strtoull(a, NULL, 0), n = strtoull(b, NULL, 0);
                if (n > 4096) n = 4096;
                uint8_t tmp[4096];
                if (nfdbg_read_mem(d, addr, tmp, n) != NFDBG_OK) printf("{\"error\":\"range\"}\n");
                else {
                    printf("{\"addr\":%llu,\"len\":%llu,\"bytes\":[", (unsigned long long)addr, (unsigned long long)n);
                    for (uint64_t i = 0; i < n; i++) printf("%s%u", i ? "," : "", tmp[i]);
                    printf("]}\n");
                }
            }
        }
        else if (!strcmp(cmd, "step")) {
            char *a = strtok(NULL, " \t\r\n");
            uint64_t n = a ? strtoull(a, NULL, 0) : 1;
            nfdbg_step_forward(d, n);
            emit_state(d);
        }
        else if (!strcmp(cmd, "continue") || !strcmp(cmd, "c")) { nfdbg_continue(d); emit_state(d); }
        else if (!strcmp(cmd, "break")) {
            char *a = strtok(NULL, " \t\r\n");
            if (!a) printf("{\"error\":\"break needs an instr\"}\n");
            else { nfdbg_break_set(d, strtoull(a, NULL, 0)); printf("{\"ok\":true}\n"); }
        }
        else if (!strcmp(cmd, "unbreak")) {
            char *a = strtok(NULL, " \t\r\n");
            if (!a) printf("{\"error\":\"unbreak needs an instr\"}\n");
            else { nfdbg_break_clear(d, strtoull(a, NULL, 0)); printf("{\"ok\":true}\n"); }
        }
        else if (!strcmp(cmd, "seek")) {
            char *a = strtok(NULL, " \t\r\n");
            if (!a) printf("{\"error\":\"seek needs a step\"}\n");
            else if (nfdbg_seek(d, strtoull(a, NULL, 0)) != NFDBG_OK) printf("{\"error\":\"range\"}\n");
            else emit_state(d);
        }
        else if (!strcmp(cmd, "rstep")) { nfdbg_reverse_step(d); emit_state(d); }
        else if (!strcmp(cmd, "rcontinue")) { nfdbg_reverse_continue(d); emit_state(d); }
        else if (!strcmp(cmd, "stepline")) { nfdbg_step_line(d); emit_state(d); }
        else if (!strcmp(cmd, "rstepline")) { nfdbg_reverse_step_line(d); emit_state(d); }
        else if (!strcmp(cmd, "src")) emit_src(d);
        else if (!strcmp(cmd, "func")) { const char *fn = nfdbg_func_name(d); if (fn) { printf("{\"func\":"); jstr(fn); printf("}\n"); } else printf("{\"func\":null}\n"); }
        else if (!strcmp(cmd, "locals")) emit_locals(d);
        else if (!strcmp(cmd, "frame")) printf("{\"ret_reg\":%d}\n", nfdbg_frame_ret_reg(d));
        else { printf("{\"error\":\"unknown command\",\"cmd\":"); jstr(cmd); printf("}\n"); }
        fflush(stdout);
    }
    nfdbg_close(d);
    return 0;
}
