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
 * STATUS: v1. The region is BUFFERED: frc writes the per-register certificate (#@secret / #@endcrypt)
 * AFTER the body ops (its crypt_end), so the body is collected and only lowered once the cert's
 * secret set and ranges are known. It emits REGION_BEGIN, one INPUT_SECRET per secret input (the
 * #@secret registers other than the result, in ASCENDING REGISTER-NUMBER order = slot order), the
 * lowered body, then REVEAL(result) and REGION_END. INPUT_SECRET carries the input's SLOT index (the
 * faithful host looks the pre-loaded ciphertext up by slot, nf_fhe_load_input order), not a plaintext.
 * Register order is the ONLY ordering frc's cert guarantees — crypt_end prints a #@secret line per
 * live secret register, register by register — so the slot convention is keyed to the register number,
 * never to the line position, which would silently mislabel a future multi-input / reordered emit.
 *
 * frc currently lowers exactly ONE branchless op per region — a secret +, &&, ||, ^ of two ranged
 * secret operands into a dedicated result register (dest != operand, result bound = the sum of the
 * operand bounds, the proved NAlu rule); everything else (subtract, multiply, shift, compare, a
 * chain, a second op) is refused at compile time. The pass also carries SELECT, MULCONST, CONST and
 * the public-operand paths for the richer surface the if-conv / oblivious-loop / index lowerings
 * will emit; frc does not emit those yet, so they stay dormant. Width casts are WIDEN-ONLY and done
 * by the host (a u8 operand of a u16-result add is widened up, never truncated). Decrypt-level
 * checking of the lowered circuit awaits build/nfrun-fhe; here the output is checked to assemble
 * under nfas and against the golden emit shape (tests/).
 *
 * Input:  nanoFahr assembly with the comment-staged cert in the `#@` metadata channel (nfas ignores
 *         `#` and `;` comments). Range bounds are exclusive-upper (LO..HI, so 0..256 = u8). The cert
 *         TRAILS the body, exactly as frc emits it:
 *           #@crypt NAME              (the `crypt guard NAME` region identifier)
 *           ...body ops...
 *           #@secret rK LO..HI         (one per secret register, incl. the result; width=ceil(log2 HI))
 *           #@endcrypt result=rK
 *         We match the keyword cores (crypt/secret/endcrypt) at a word boundary on comment lines
 *         only, so the exact `#@` prefix spelling can still move with the emitter.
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
static int in_region = 0;            /* currently collecting a crypt region's body + trailing cert */
static char region_name[64] = "";    /* the region's cert/tooling identifier (crypt guard NAME) */
static int result_reg = -1;
static int is_secret[16];     /* register is in the cert secret set */
static int width_bits[16];    /* its range width in bits */
static int is_handle[16];     /* register currently holds a ciphertext handle (not a plaintext) */

/* The region is buffered because frc writes the #@secret / #@endcrypt certificate AFTER the body
 * ops (crypt_end), so the body cannot be lowered until the cert's secret set and ranges are known.
 * We stash the #@crypt and #@secret comment lines (re-emitted for traceability), the #@endcrypt
 * line, and the body, then flush the whole region once #@endcrypt arrives. */
#define MAX_BODY 1024
static char crypt_line[512];
static char endcrypt_line[512];
static char secret_lines[16][512];
static int  n_secret_lines = 0;
static char body[MAX_BODY][512];
static int  n_body = 0;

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
    if (op == OP_REGION_BEGIN)
        printf("    ; -> host REGION_BEGIN %s\n", region_name[0] ? region_name : "(unnamed)");
    else
        printf("    ; -> host REGION_END\n");
    emit_r1(op, 1, 0, -1);
    printf("      li   r%d, 0\n", ABI_B);
    emit_call_capture(-1);
}

/* INPUT_SECRET: the input's SLOT index in r2; the faithful host looks the pre-loaded ciphertext up
 * by slot (nf_fhe_load_input order). The result handle is captured into dest. The runner must load
 * the region's inputs in ascending register-number order (result excluded) so slot k is this register. */
static void emit_input_secret(int dest, int slot) {
    int wc = width_code(width_bits[dest]);
    printf("    ; -> host INPUT_SECRET slot=%d -> r%d\n", slot, dest);
    emit_r1(OP_INPUT_SECRET, wc, 0, -1);
    printf("      li   r%d, %d\n", ABI_B, slot);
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

/* CONST a public register's runtime value; the handle is LEFT IN r0 and threaded into the next
 * op (nothing between here and that op's r1/r2 build touches r0). No capture into a named reg. */
static void emit_const_to_r0(int pub_reg, int wc) {
    printf("    ; -> host CONST (materialise public r%d)\n", pub_reg);
    emit_r1(OP_CONST, wc, 0, -1);
    printf("      mov  r%d, r%d\n", ABI_B, pub_reg);   /* r2 = the public plaintext value */
    printf("      host %d\n", CAP_FHE);                 /* r0 = the CONST handle */
}

/* A two-input op (ADD, or BIN sub) at operation width wc. Each operand is a register; *_pub marks
 * a public plaintext that must be CONST-materialised first (handles stay as handles). At most one
 * operand may be public — the lowerings never put two public operands into one secret op. */
static void emit_two_input(int op, int sub, int dest, int wc, int a, int a_pub, int b, int b_pub) {
    if (a_pub && b_pub) die("two public operands into a secret op (unsupported)", "");
    const char *name = op == OP_ADD ? "ADD" : "BIN";
    if (a_pub) {
        emit_const_to_r0(a, wc);                  /* handle_a -> r0 (must precede the op) */
        printf("    ; -> host %s\n", name);
        emit_r1(op, wc, sub, ABI_RET);            /* r1 uses r0 as the threaded handle_a */
        printf("      mov  r%d, r%d\n", ABI_B, b);
    } else if (b_pub) {
        emit_const_to_r0(b, wc);                  /* handle_b -> r0 (must precede the op) */
        printf("    ; -> host %s\n", name);
        emit_r1(op, wc, sub, a);
        printf("      mov  r%d, r%d\n", ABI_B, ABI_RET);   /* r2 = r0 (threaded CONST handle) */
    } else {
        printf("    ; -> host %s\n", name);
        emit_r1(op, wc, sub, a);
        printf("      mov  r%d, r%d\n", ABI_B, b);
    }
    emit_call_capture(dest);
    is_handle[dest] = 1;
}

/* MUL with exactly one secret operand -> MULCONST(secret handle, scalar = the public reg value). */
static void emit_mulconst(int dest, int wc, int secret_handle, int scalar_reg) {
    printf("    ; -> host MULCONST\n");
    emit_r1(OP_MULCONST, wc, 0, secret_handle);
    printf("      mov  r%d, r%d\n", ABI_B, scalar_reg);
    emit_call_capture(dest);
    is_handle[dest] = 1;
}

/* add/sub/mul/and/or/xor/shl/shr/ltu/eq mnemonic -> BIN sub-selector, or -1. */
static int bin_sub_of(const char *mnem) {
    if (!strcmp(mnem, "sub")) return BIN_SUB;
    if (!strcmp(mnem, "mul")) return BIN_MUL;
    if (!strcmp(mnem, "and")) return BIN_AND;
    if (!strcmp(mnem, "or"))  return BIN_OR;
    if (!strcmp(mnem, "xor")) return BIN_XOR;
    if (!strcmp(mnem, "shl")) return BIN_SHL;
    if (!strcmp(mnem, "shr")) return BIN_SHR;
    if (!strcmp(mnem, "ltu")) return BIN_LTU;
    if (!strcmp(mnem, "eq"))  return BIN_EQ;
    return -1;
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

/* Find keyword kw in line only where it begins at a word boundary (start-of-line, or a preceding
 * char that is not alphanumeric or '_'). So "crypt" matches "#@crypt"/"; crypt" but never the
 * "crypt" inside "encrypt", "decrypt" or "endcrypt". */
static const char *find_token(const char *line, const char *kw) {
    for (const char *p = strstr(line, kw); p; p = strstr(p + 1, kw)) {
        char prev = (p == line) ? ' ' : p[-1];
        if (!isalnum((unsigned char)prev) && prev != '_') return p;
    }
    return NULL;
}

/* The cert markers live in the `#@` metadata channel. We match the keyword CORES at a word boundary
 * (so the exact prefix spelling can still finalise with the emitter) but only on comment lines, so a
 * keyword in code is never mistaken for a marker. A crypt region is keyed by a NAME (the `crypt
 * guard NAME` identifier, grammar `crypt = "crypt" NAME block`), not a numeric id. */
#define TOK_CRYPT    "crypt"
#define TOK_SECRET   "secret"
#define TOK_ENDCRYPT "endcrypt"

static int is_comment_line(const char *s) {
    while (*s == ' ' || *s == '\t') s++;
    return *s == '#' || *s == ';';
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
    /* add/sub/mul/and/or/xor/shl/shr/ltu/eq with a secret destination. A non-secret operand is a
     * public plaintext: the cert's secret-set membership IS the discriminator (no explicit marker). */
    if (d >= 0 && is_secret[d] && nt == 3) {
        int a = reg_of(tok[1]), b = reg_of(tok[2]);
        if (a < 0 || b < 0) return 0;             /* not a reg-reg ALU op we rewrite */
        int a_pub = !is_handle[a], b_pub = !is_handle[b];

        /* MUL decides by secrecy: both secret -> BIN(mul) ct x ct; exactly one secret ->
         * MULCONST(handle, scalar = the public operand's register value). */
        if (strcmp(mnem, "mul") == 0) {
            int wc = width_code(width_bits[d]);
            if (!a_pub && !b_pub) { emit_two_input(OP_BIN, BIN_MUL, d, wc, a, 0, b, 0); return 1; }
            if (a_pub != b_pub)   { emit_mulconst(d, wc, a_pub ? b : a, a_pub ? a : b); return 1; }
            die("mul with two public operands (unsupported)", mnem);
        }

        int is_add = strcmp(mnem, "add") == 0;
        int sub = is_add ? 0 : bin_sub_of(mnem);
        if (!is_add && sub < 0) return 0;         /* not an op we rewrite */
        int op = is_add ? OP_ADD : OP_BIN;

        /* A compare (ltu/eq) runs at its operands' shared width and yields a Bool selector; every
         * other op produces the destination's cert width. Invariant: compare width =
         * max(width(secret), width(public)). The emitter guarantees a compare's operands have equal
         * cert width (same type => same range), so the secret operand's width is it and CONST of the
         * public is a no-op widen. A public operand wider than the secret must widen UP to its own
         * width — never truncate the public down to the secret's, which can flip the compare. */
        int is_cmp = (sub == BIN_LTU || sub == BIN_EQ);
        int wref = a_pub ? b : a;   /* the handle (secret) operand carries the cert width */
        int wc = is_cmp ? width_code(width_bits[wref]) : width_code(width_bits[d]);

        emit_two_input(op, sub, d, wc, a, a_pub, b, b_pub);
        return 1;
    }
    return 0;
}

/* ---- buffered region flush ------------------------------------------------------------------ */

/* Emit a fully-collected crypt region: REGION_BEGIN, an INPUT_SECRET per secret input (every
 * #@secret register other than the result, in declaration = slot order), the body with its secret
 * ops lowered (everything else passed through), then REVEAL(result) and REGION_END. */
static void flush_region(void) {
    printf("%s", crypt_line);
    emit_region(OP_REGION_BEGIN);
    for (int i = 0; i < n_secret_lines; i++) printf("%s", secret_lines[i]);

    /* Slot = the input's rank in ASCENDING register-number order, the only ordering frc's #@secret
     * lines guarantee (crypt_end prints a line per live secret register, register by register). Keyed
     * to the register number, never the line position, so a future reordered emit can't mislabel a
     * slot; the key-holder/runner pre-loads inputs in the same order, so slot k is this register. */
    int slot = 0;
    for (int rk = 0; rk < 16; rk++) {
        if (!is_secret[rk] || rk == result_reg) continue;   /* result is produced inside, not an input */
        emit_input_secret(rk, slot++);
    }
    for (int i = 0; i < n_body; i++)
        if (!handle_region_op(body[i])) printf("%s", body[i]);

    if (endcrypt_line[0]) printf("%s", endcrypt_line);
    if (result_reg >= 0) emit_reveal(result_reg);
    emit_region(OP_REGION_END);
    in_region = 0;
}

/* While in a region, collect each line: parse+stash the trailing #@secret cert lines, flush on
 * #@endcrypt, and buffer every other line as body. Always consumes the line. */
static void collect_region_line(char *line) {
    const char *p;
    if (is_comment_line(line)) {
        if ((p = find_token(line, TOK_ENDCRYPT)) != NULL) {
            if (sscanf(p, TOK_ENDCRYPT " result=r%d", &result_reg) != 1) result_reg = -1;
            strncpy(endcrypt_line, line, sizeof endcrypt_line - 1);
            endcrypt_line[sizeof endcrypt_line - 1] = 0;
            flush_region();
            return;
        }
        if ((p = find_token(line, TOK_SECRET)) != NULL) {
            int rk, lo, hi;
            if (sscanf(p, TOK_SECRET " r%d %d..%d", &rk, &lo, &hi) == 3 && rk >= 0 && rk < 16) {
                int bits = 0; while ((1 << bits) < hi) bits++;   /* ceil(log2(hi)), hi exclusive */
                (void)lo;
                is_secret[rk] = 1; width_bits[rk] = bits ? bits : 1;
            }
            if (n_secret_lines < 16) {
                strncpy(secret_lines[n_secret_lines], line, 511);
                secret_lines[n_secret_lines][511] = 0;
                n_secret_lines++;
            }
            return;
        }
        /* a plain comment inside the region: buffer it as body (replayed verbatim). */
    }
    if (n_body >= MAX_BODY) die("crypt region too large to buffer", region_name);
    strncpy(body[n_body], line, 511); body[n_body][511] = 0; n_body++;
}

/* A `#@crypt NAME` comment opens a region: reset state and stash the marker. Returns 1 if it did. */
static int start_region(const char *line) {
    const char *p;
    if (!is_comment_line(line)) return 0;
    if ((p = find_token(line, TOK_CRYPT)) == NULL) return 0;   /* word boundary: "endcrypt" misses */
    in_region = 1; result_reg = -1; n_secret_lines = 0; n_body = 0;
    endcrypt_line[0] = 0;
    memset(is_secret, 0, sizeof is_secret);
    memset(width_bits, 0, sizeof width_bits);
    memset(is_handle, 0, sizeof is_handle);
    if (sscanf(p, TOK_CRYPT " %63s", region_name) != 1) region_name[0] = 0;
    strncpy(crypt_line, line, sizeof crypt_line - 1); crypt_line[sizeof crypt_line - 1] = 0;
    return 1;
}

int main(int argc, char **argv) {
    FILE *in = stdin;
    if (argc > 1) { in = fopen(argv[1], "r"); if (!in) die("cannot open", argv[1]); }

    printf("; nfcrypt: crypt regions lowered to host %d (CAP_FHE) calls. Do not hand-edit.\n", CAP_FHE);
    char line[512];
    while (fgets(line, sizeof line, in)) {
        if (in_region) { collect_region_line(line); continue; }
        if (start_region(line)) continue;
        printf("%s", line);                        /* outside any region: pass through unchanged */
    }
    if (in_region) die("crypt region not closed by #@endcrypt", region_name);
    if (in != stdin) fclose(in);
    return 0;
}
