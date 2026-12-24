/* nfcrypt — the crypt lowering pass (NTL -> NTL).
 *
 * A compile-time rewrite that sits in the lowering toolchain BETWEEN the oblivious-NTL emitter
 * and the assembler (nfas). It consumes oblivious NTL (ordinary nanoFahr assembly where the ops
 * inside a crypt region act on secret-labelled registers, per the proved fheIfConv / fheObLoop /
 * fheObIndex lowerings) plus a comment-staged certificate, and emits ordinary nanoFahr assembly in
 * which every secret-labelled op is replaced by an explicit `host <CAP_FHE>` call encoding the
 * homomorphic gate (the host-call ABI). The UNCHANGED proved runner then executes the output via
 * its already-proved generic word-@host path — this pass reopens no runtime proof.
 *
 * It is TRUSTED, not proved: that a `host SELECT` etc. computes the FHE analogue of an NSel etc. is
 * the trusted secret-op -> homomorphic-op mapping, above the proved core. Its compile-time
 * obligation is that the rewrite preserves obliviousness and aligns with the proved lowering models;
 * that obligation is checkable against those models, it is not discharged here.
 *
 * STATUS: v0 skeleton. Fully handles REGION_BEGIN/END, INPUT_SECRET (demo form), SELECT and REVEAL
 * (the if-conv region). Generic ADD / BIN over secret-handle operands are wired. Not yet done, and
 * marked where they arise: MULCONST (needs the public-scalar value, not just a register), CONST
 * materialisation of a public operand feeding a secret op, and the compare-to-public-constant path
 * for the loop/index lowerings. Those depend on the concrete emit convention (how a public operand
 * or scalar is carried), to be pinned with the emitter.
 *
 * Input:  nanoFahr assembly with the comment-staged cert in the `#@` metadata channel (nfas
 *         ignores `#` and `;` comments). Range bounds are exclusive-upper (LO..HI, so 0..256 = u8):
 *           #@crypt region=N
 *           #@secret rK LO..HI         (per-register range; width = ceil(log2(HI)) bits)
 *           ...ops...
 *           #@endcrypt result=rK
 *         The exact token spelling finalises with the emitter; we match the keyword cores
 *         (crypt/secret/endcrypt) on comment lines only, so the prefix can still move.
 * Output: nanoFahr assembly ready for nfas, secret ops rewritten to host calls.
 *
 * Usage:  nfcrypt [input.nfahr]   (stdin if no file) -> stdout.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>

/* ---- the host-call ABI (locked v1) ---------------------------------------------------------- */
#define CAP_FHE 13

/* opcodes (r1 bits 56..63) */
enum { OP_REGION_BEGIN = 0, OP_CONST = 1, OP_INPUT_SECRET = 2, OP_ADD = 3, OP_MULCONST = 4,
       OP_BIN = 5, OP_PBS = 6, OP_SELECT = 7, OP_REVEAL = 8, OP_REGION_END = 9 };

/* BIN sub-selectors (r1 bits 40..47) */
enum { BIN_SUB = 0, BIN_MUL = 1, BIN_AND = 2, BIN_OR = 3, BIN_XOR = 4, BIN_SHL = 5, BIN_SHR = 6,
       BIN_LTU = 7, BIN_EQ = 8 };

/* The @host word call reads r1, r2 and writes r0. r1 packs opcode<<56 | wc<<48 | sub<<40 | handleA
 * (low 32 bits); r2 carries handleB / an immediate; SELECT packs r2 = (thenH<<32) | elseH and keeps
 * the cond handle in r1's handleA field. `wc` is the output-width CODE: 1=u8, 2=u16, 4=u32, 8=u64. */

/* ---- reserved-register convention (pinned in the spec, grounded in the proved lowerings) ----
 * The oblivious lowering reserves {r0, r1, r2, r12} — never live across a secret op inside a crypt
 * region — and keeps every live value (secret handles + live public) in r3..r10 and r13. r11 is
 * hardwired 0, r14 the stack pointer, r15 the return address: all sacrosanct, never touched here
 * (an earlier draft wrongly used r14/r15 as scratch, which would have destroyed the frame).
 * The expansion uses r0 (@host answer), r1/r2 (@host inputs) and ONE scratch, r12, to build the
 * 64-bit control word: `li` is 32-bit and shifts take a register amount, so r1 is built with
 * li+shl+or, borrowing r2 as the transient shift-amount register before r2 gets its final value.
 * A CONST materialised from a public operand is threaded through r0 into the next op, so no
 * persistent handle temp is needed for the one-public-operand shapes the lowerings emit. */
#define SC      12   /* the one scratch register */
#define ABI_A   1    /* @host input r1 */
#define ABI_B   2    /* @host input r2 (also the transient shift-amount register) */
#define ABI_RET 0    /* @host answer r0 */

/* ---- cert / region state -------------------------------------------------------------------- */
static int in_region = 0;
static int region_id = -1;
static int result_reg = -1;
static int is_secret[16];     /* register is in the cert secret set */
static int width_bits[16];    /* its range width in bits */
static int is_handle[16];     /* register currently holds a ciphertext handle (not a plaintext) */
static int input_secret_count = 0;

static int width_code(int bits) {
    if (bits <= 8) return 1;
    if (bits <= 16) return 2;
    if (bits <= 32) return 4;
    return 8;
}

static void die(const char *msg, const char *detail) {
    fprintf(stderr, "nfcrypt: %s%s%s\n", msg, detail ? ": " : "", detail ? detail : "");
    exit(1);
}

/* ---- host-call emission --------------------------------------------------------------------- */

/* Emit the instructions that build r1 = (op<<56)|(wc<<48)|(sub<<40) | (handle_a reg, or none). */
static void emit_r1(int op, int wc, int sub, int handle_a_reg) {
    long fixed = ((long)op << 16) | ((long)wc << 8) | (long)sub;   /* 24-bit, fits a 32-bit li */
    printf("      li   r%d, %ld\n", SC, fixed);
    printf("      li   r%d, 40\n", ABI_B);                          /* r2: transient shift amount */
    printf("      shl  r%d, r%d, r%d\n", SC, SC, ABI_B);            /* r_SC = fixed << 40 */
    if (handle_a_reg >= 0)
        printf("      or   r%d, r%d, r%d\n", ABI_A, SC, handle_a_reg);
    else
        printf("      mov  r%d, r%d\n", ABI_A, SC);
    /* every caller sets r2 to its final value after this, overwriting the transient shift amount */
}

static void emit_call_capture(int dest_reg) {
    printf("      host %d\n", CAP_FHE);
    if (dest_reg >= 0)
        printf("      mov  r%d, r%d\n", dest_reg, ABI_RET);
}

/* REGION_BEGIN / REGION_END: bookkeeping, no handle_a, r2 = 0, no capture. */
static void emit_region(int op) {
    printf("    ; -> host %s\n", op == OP_REGION_BEGIN ? "REGION_BEGIN" : "REGION_END");
    emit_r1(op, 1, 0, -1);
    printf("      li   r%d, 0\n", ABI_B);
    emit_call_capture(-1);
}

/* INPUT_SECRET (demo form): plaintext immediate in r2, result handle in dest. */
static void emit_input_secret(int dest, long plaintext) {
    int wc = width_code(width_bits[dest]);
    printf("    ; -> host INPUT_SECRET src%d (demo: plaintext immediate)\n", input_secret_count++);
    emit_r1(OP_INPUT_SECRET, wc, 0, -1);
    printf("      li   r%d, %ld\n", ABI_B, plaintext);
    emit_call_capture(dest);
    is_handle[dest] = 1;
}

/* SELECT: cond handle in r1's handle_a field; r2 = (then<<32)|else. */
static void emit_select(int dest, int cond, int then_r, int else_r) {
    int wc = width_code(width_bits[dest]);
    printf("    ; -> host SELECT\n");
    emit_r1(OP_SELECT, wc, 0, cond);
    printf("      li   r%d, 32\n", SC);
    printf("      shl  r%d, r%d, r%d\n", SC, then_r, SC);            /* SC = then << 32 (amount then result) */
    printf("      or   r%d, r%d, r%d\n", ABI_B, SC, else_r);         /* r2 = (then<<32)|else */
    emit_call_capture(dest);
    is_handle[dest] = 1;
}

/* ADD(ct,ct) / generic BIN(ct,ct): handle_a in r1, handle_b in r2. */
static void emit_binary(int op, int sub, int dest, int a, int b) {
    int wc = width_code(width_bits[dest]);
    printf("    ; -> host %s\n", op == OP_ADD ? "ADD" : "BIN");
    emit_r1(op, wc, sub, a);
    printf("      mov  r%d, r%d\n", ABI_B, b);
    emit_call_capture(dest);
    is_handle[dest] = 1;
}

/* REVEAL: handle in r1's handle_a field; plaintext returned into the result register. */
static void emit_reveal(int reg) {
    int wc = width_code(width_bits[reg] ? width_bits[reg] : 8);
    printf("    ; -> host REVEAL result=r%d\n", reg);
    emit_r1(OP_REVEAL, wc, 0, reg);
    printf("      li   r%d, 0\n", ABI_B);
    emit_call_capture(reg);
    is_handle[reg] = 0;
}

/* ---- parsing -------------------------------------------------------------------------------- */

/* Parse "rN" -> 0..15, or -1. */
static int reg_of(const char *t) {
    if (!t || (t[0] != 'r' && t[0] != 'R')) return -1;
    char *end;
    long n = strtol(t + 1, &end, 10);
    if (*end != 0 || n < 0 || n > 15) return -1;
    return (int)n;
}

/* Lowercase, strip leading ws. */
static char *lstrip(char *s) { while (*s == ' ' || *s == '\t') s++; return s; }

/* The cert markers live in the `#@` metadata channel. We match the keyword CORES (so the exact
 * prefix spelling can still finalise with the emitter) but only on comment lines, so a keyword in
 * code is never mistaken for a marker. `endcrypt` is checked before `crypt` because "crypt" is a
 * substring of "endcrypt". */
#define TOK_CRYPT    "crypt"
#define TOK_SECRET   "secret"
#define TOK_ENDCRYPT "endcrypt"

static int is_comment_line(const char *s) {
    while (*s == ' ' || *s == '\t') s++;
    return *s == '#' || *s == ';';
}

static int handle_cert_marker(const char *line) {
    const char *p;
    if (!is_comment_line(line)) return 0;
    if ((p = strstr(line, TOK_ENDCRYPT)) != NULL) {
        if (sscanf(p, TOK_ENDCRYPT " result=r%d", &result_reg) != 1) result_reg = -1;
        printf("%s", line);                 /* keep the marker as a comment for traceability */
        if (result_reg >= 0) emit_reveal(result_reg);
        emit_region(OP_REGION_END);
        in_region = 0;
        return 1;
    }
    if ((p = strstr(line, TOK_CRYPT)) != NULL && strstr(p, "region") != NULL) {
        in_region = 1; result_reg = -1; input_secret_count = 0;
        memset(is_secret, 0, sizeof is_secret);
        memset(width_bits, 0, sizeof width_bits);
        memset(is_handle, 0, sizeof is_handle);
        if (sscanf(p, TOK_CRYPT " region=%d", &region_id) != 1) region_id = -1;
        printf("%s", line);
        emit_region(OP_REGION_BEGIN);
        return 1;
    }
    if ((p = strstr(line, TOK_SECRET)) != NULL) {
        int rk, lo, hi;
        if (sscanf(p, TOK_SECRET " r%d %d..%d", &rk, &lo, &hi) == 3 && rk >= 0 && rk < 16) {
            int bits = 0; while ((1 << bits) < hi) bits++;   /* ceil(log2(hi)), hi exclusive */
            (void)lo;
            is_secret[rk] = 1; width_bits[rk] = bits ? bits : 1;
        }
        printf("%s", line);
        return 1;
    }
    return 0;
}

/* Returns 1 if it rewrote a secret op, 0 to pass the line through unchanged. */
static int handle_region_op(char *line) {
    char work[512];
    strncpy(work, line, sizeof work - 1); work[sizeof work - 1] = 0;
    /* strip trailing comment for parsing */
    for (char *q = work; *q; q++) if (*q == ';' || *q == '#') { *q = 0; break; }

    char *s = lstrip(work);
    if (*s == 0) return 0;

    char mnem[32]; int off = 0;
    if (sscanf(s, "%31s%n", mnem, &off) != 1) return 0;
    /* a label like "foo:" — leave alone */
    if (strchr(mnem, ':')) return 0;

    /* tokenise the operands */
    char *ops = s + off;
    char *tok[4]; int nt = 0;
    for (char *t = strtok(ops, " ,\t\r\n"); t && nt < 4; t = strtok(NULL, " ,\t\r\n")) tok[nt++] = t;

    int d = nt > 0 ? reg_of(tok[0]) : -1;        /* destination register, by convention tok[0] */

    /* li rN, imm : a secret constant -> INPUT_SECRET (demo form) */
    if (strcmp(mnem, "li") == 0 && d >= 0 && is_secret[d] && nt == 2) {
        long imm = strtol(tok[1], NULL, 0);        /* plaintext carried into INPUT_SECRET's r2 */
        emit_input_secret(d, imm);
        return 1;
    }
    /* sel rD, rC, rT, rE -> SELECT */
    if (strcmp(mnem, "sel") == 0 && d >= 0 && is_secret[d] && nt == 4) {
        int c = reg_of(tok[1]), t = reg_of(tok[2]), e = reg_of(tok[3]);
        if (c < 0 || t < 0 || e < 0) die("sel: bad register operand in secret region", line);
        emit_select(d, c, t, e);
        return 1;
    }
    /* add/sub/mul/and/or/xor/shl/shr with a secret destination */
    if (d >= 0 && is_secret[d] && nt == 3) {
        int a = reg_of(tok[1]), b = reg_of(tok[2]);
        if (a < 0 || b < 0) return 0;             /* not a reg-reg ALU op we rewrite */
        int both_handles = is_handle[a] && is_handle[b];
        if (!both_handles) {
            /* A public operand must first become a CONST handle (or MULCONST by a public scalar).
             * That needs the emit convention for carrying the public value — pin with the emitter. */
            fprintf(stderr, "nfcrypt: TODO public-operand/CONST path for: %s", line);
            die("unsupported secret op with a public operand (v0)", mnem);
        }
        if (strcmp(mnem, "add") == 0) { emit_binary(OP_ADD, 0, d, a, b); return 1; }
        int sub = -1;
        if (strcmp(mnem, "sub") == 0) sub = BIN_SUB;
        else if (strcmp(mnem, "mul") == 0) sub = BIN_MUL;
        else if (strcmp(mnem, "and") == 0) sub = BIN_AND;
        else if (strcmp(mnem, "or")  == 0) sub = BIN_OR;
        else if (strcmp(mnem, "xor") == 0) sub = BIN_XOR;
        else if (strcmp(mnem, "shl") == 0) sub = BIN_SHL;
        else if (strcmp(mnem, "shr") == 0) sub = BIN_SHR;
        else if (strcmp(mnem, "ltu") == 0) sub = BIN_LTU;
        else if (strcmp(mnem, "eq")  == 0) sub = BIN_EQ;
        if (sub >= 0) { emit_binary(OP_BIN, sub, d, a, b); return 1; }
    }
    return 0;
}

int main(int argc, char **argv) {
    FILE *in = stdin;
    if (argc > 1) { in = fopen(argv[1], "r"); if (!in) die("cannot open", argv[1]); }

    printf("; nfcrypt: crypt regions lowered to host %d (CAP_FHE) calls. Do not hand-edit.\n", CAP_FHE);
    char line[512];
    while (fgets(line, sizeof line, in)) {
        if (handle_cert_marker(line)) continue;
        if (in_region && handle_region_op(line)) continue;
        printf("%s", line);                        /* pass through unchanged */
    }
    if (in != stdin) fclose(in);
    return 0;
}
