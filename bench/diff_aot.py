#!/usr/bin/env python3
"""The same differential test for the translator. Translates COUNT random legal-looking
programs to C, builds them with COMPILER, and compares each with nf_step at several fuels.
Usage: diff_aot.py COUNT OUTDIR COMPILER [FLAGS...]"""
import os, random, struct, subprocess, sys

count, out, cc, flags = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4:]
here = os.path.dirname(os.path.abspath(__file__))
os.makedirs(out, exist_ok=True)
rng = random.Random(1)

def instr(n):
    op = rng.choice([2, 3, 4, 5, 6, 7, 28, 29, 30, 31, 80, 36, 37, 38, 39] + list(range(16, 28)) * 2 + [32, 33, 34, 35] * 3 + [48, 49, 49, 50, 51, 51, 1, 64, 65])
    a, b, c, imm = rng.randrange(16), rng.randrange(16), rng.randrange(16), 0
    if op == 2:
        imm = (rng.randrange(n + 6) - 2) & 0xffffffff; b = c = 0
    elif 3 <= op <= 7:
        c = 0
    elif 32 <= op <= 39:
        imm = (rng.randrange(80) - 8) & 0xffffffff; c = 0
    elif op in (48, 49, 50):
        imm = rng.randrange(n + 2); b = c = 0
        if op == 48: a = 0
    elif op in (51, 1):
        b = c = 0
    elif op in (64, 65):
        imm = rng.randrange(3); a = b = c = 0
    if rng.randrange(50) == 0:
        c = rng.randrange(256)
    if rng.randrange(80) == 0:
        op = rng.randrange(256)
    return struct.pack("<BBBBI", op, a, b, c, imm)

decls, table, files, tests = [], [], [], []
for i in range(count):
    n = rng.randrange(1, 40)
    code = b"".join(instr(n) for _ in range(n))
    ms = 64
    nf = os.path.join(out, f"r{i}.nfb")
    with open(nf, "wb") as f:
        f.write(struct.pack("<IIQQQQQQ", 1212237390, 1, n, ms, 16, 0, 0, 0) + code)
    for v in ("calls", "any"):
        c = os.path.join(out, f"r{i}_{v}.c")
        subprocess.check_call([sys.executable, os.path.join(here, "nf2c.py"), nf, f"r{i}", v, c])
        files.append(c)
        decls.append(f"void aot_r{i}_{v}(const nf_prog *p, nf_state *s);")
        table.append(f'    {{aot_r{i}_{v}, {n}, code_{i}}},')
    tests.append("static const uint8_t code_%d[] = {%s};" % (i, ",".join(map(str, code))))

main = os.path.join(out, "main.c")
with open(main, "w") as f:
    f.write('#include <stdio.h>\n#include <string.h>\n#include "bench.h"\n')
    f.write("\n".join(decls + tests) + "\n")
    f.write("static const struct { void (*run)(const nf_prog *, nf_state *); uint64_t n; const uint8_t *code; } T[] = {\n")
    f.write("\n".join(table) + "\n};\n")
    f.write(r'''
static uint64_t rs = 7;
static uint64_t rnd(void) { rs = rs * 6364136223846793005ULL + 1442695040888963407ULL; return rs >> 33; }
static uint64_t wh(void *c, uint32_t k, uint64_t x, uint64_t y) { (void)c; return x * 3 + y + k; }
static uint64_t bh(void *c, uint32_t k, uint64_t g, uint8_t *b, uint64_t in, uint64_t lim, uint64_t *o)
{ (void)c; (void)k; (void)b; *o = g == 77 ? lim + 1 : 0; return in; }
static const uint8_t granted[2] = {1, 0};
static uint8_t m0[72], m1[72], m2[72], io[16];
int main(void) {
    static uint64_t ends[16];
    uint64_t t, r, done = 0;
    for (t = 0; t < sizeof(T) / sizeof(T[0]); t = t + 1) {
        for (r = 0; r < 40; r = r + 1) {
            /* Static: CompCert's Apple Silicon defect, see tests/stack_audit.py. */
            static nf_prog p; static nf_state a, b; uint64_t i;
            memset(&p, 0, sizeof(p));
            p.code = T[t].code; p.code_len = T[t].n; p.mem_size = 64;
            p.granted = granted; p.granted_len = 2; p.host = wh; p.host_io = bh; p.io_buf = io; p.io_cap = 16;
            memset(&a, 0, sizeof(a));
            for (i = 0; i < 16; i = i + 1) { a.regs[i] = rnd() % 4 == 0 ? (rnd() << 33) ^ rnd() : rnd() % (T[t].n + 4); }
            if (rnd() % 4 == 0) { a.regs[5] = 77; }
            for (i = 0; i < 64; i = i + 1) { m0[i] = (uint8_t)rnd(); }
            a.pc = rnd() % 16 == 0 ? T[t].n + rnd() % 3 : rnd() % T[t].n;
            a.fuel = rnd() % 4 == 0 ? rnd() % 6 : rnd() % 400;
            b = a;
            memcpy(m1, m0, 64); memcpy(m2, m0, 64);
            p.mem = m1;
            while (a.status == NF_RUNNING) { nf_step(&p, &a); }
            p.mem = m2;
            T[t].run(&p, &b);
            if (memcmp(a.regs, b.regs, sizeof(a.regs)) != 0 || a.pc != b.pc || a.fuel != b.fuel
                || a.status != b.status || a.halt_code != b.halt_code || memcmp(m1, m2, 64) != 0) {
                fprintf(stderr, "entry %llu run %llu differs: status %u/%u pc %llu/%llu fuel %llu/%llu\n",
                    (unsigned long long)t, (unsigned long long)r, a.status, b.status,
                    (unsigned long long)a.pc, (unsigned long long)b.pc, (unsigned long long)a.fuel, (unsigned long long)b.fuel);
                return 1;
            }
            ends[a.status & 15] = ends[a.status & 15] + 1;
            done = done + 1;
        }
    }
    printf("PASS diff_aot: %llu runs exact; endings:", (unsigned long long)done);
    for (t = 0; t < 16; t = t + 1) { if (ends[t]) { printf(" %llu=%llu", (unsigned long long)t, (unsigned long long)ends[t]); } }
    printf("\n");
    return 0;
}
''')
exe = os.path.join(out, "diff_aot")
root = os.path.dirname(here)
subprocess.check_call([cc] + flags + [f"-I{root}/src", f"-I{here}", "-o", exe, main, f"{root}/src/nf_vm.c", f"{root}/src/nf_sqrt.c"] + files)
sys.exit(subprocess.call([exe]))
