/* The nanoFahr assembler: source text in, a .nfb file out. See docs/assembly.md.

   It is outside what you have to trust. Whatever it produces runs inside the sandbox, so a
   bug here makes a wrong program, not an escape. That is why it is not proved. It also runs
   its output through nf_parse before writing it, so it cannot produce a file the loader
   rejects. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_file.h"
#include "nf_crypto.h"

#define MAX_LINE 4096
#define MAX_IMM_POS 2147483647LL
#define MAX_IMM_NEG (-2147483648LL)
#define MAX_U32 4294967295ULL
#define HEADER_BYTES 56
#define HEADER2_BYTES 72
#define REGION_BYTES 48
#define KEY_BYTES 24
#define PROVIDER_LITERAL 0   /* the key is the 32 bytes in data; no host call (reverse-runtime.md) */

enum { SEC_CODE, SEC_DATA };
enum { S_A, S_A_IMM, S_AB, S_ABC, S_ABCD, S_AB_IMM, S_TARGET, S_A_TARGET, S_CAP };

typedef struct {
    const char *name;
    int op;
    int shape;
} op_info;

static const op_info OPS[] = {
    {"halt", 1, S_A}, {"li", 2, S_A_IMM}, {"mov", 3, S_AB},
    {"sext8", 4, S_AB}, {"sext16", 5, S_AB}, {"sext32", 6, S_AB}, {"zext32", 7, S_AB},
    {"add", 16, S_ABC}, {"sub", 17, S_ABC}, {"mul", 18, S_ABC}, {"and", 19, S_ABC},
    {"or", 20, S_ABC}, {"xor", 21, S_ABC}, {"shl", 22, S_ABC}, {"shr", 23, S_ABC},
    {"ltu", 24, S_ABC}, {"eq", 25, S_ABC}, {"divu", 26, S_ABC}, {"remu", 27, S_ABC},
    {"slt", 28, S_ABC}, {"sra", 29, S_ABC}, {"divs", 30, S_ABC}, {"rems", 31, S_ABC},
    {"sel", 40, S_ABCD},
    {"mulhu", 80, S_ABC}, {"cadd", 81, S_ABC}, {"csub", 82, S_ABC}, {"cmul", 83, S_ABC},
    {"fadd", 96, S_ABC}, {"fsub", 97, S_ABC}, {"fmul", 98, S_ABC}, {"fdiv", 99, S_ABC},
    {"flt", 100, S_ABC}, {"fle", 101, S_ABC}, {"feq", 102, S_ABC},
    {"fsqrt", 104, S_AB}, {"itof", 105, S_AB}, {"ftoi", 106, S_AB}, {"ftos", 107, S_AB}, {"stof", 108, S_AB},
    {"load8", 32, S_AB_IMM}, {"load16", 36, S_AB_IMM}, {"load32", 37, S_AB_IMM}, {"load64", 33, S_AB_IMM},
    {"store8", 34, S_AB_IMM}, {"store16", 38, S_AB_IMM}, {"store32", 39, S_AB_IMM}, {"store64", 35, S_AB_IMM},
    {"jmp", 48, S_TARGET}, {"bnz", 49, S_A_TARGET}, {"jal", 50, S_A_TARGET},
    {"jr", 51, S_A}, {"host", 64, S_CAP}, {"hostio", 65, S_CAP},
};

typedef struct {
    char *name;
    uint64_t value;
    int section;
    int line;
} label;

typedef struct {
    uint8_t *bytes;
    uint64_t len;
    uint64_t cap;
} buffer;

/* The debug line table (nfas -g): one row per emitted instruction, recorded in pass 2. */
typedef struct {
    uint64_t instr;
    int line;
    int col;
    int end_col;
} dbgrow;

static label *labels;
static uint64_t label_count;
static uint64_t label_cap;
static buffer code;
static buffer data;
static uint32_t *caps;
static uint64_t cap_count;
static uint64_t cap_room;
static uint64_t needs_modules;
static uint64_t mem_size;
static int mem_set;
static uint64_t io_cap;
static int uses_hostio;
static int section;
static int pass;
static int line_no;
static const char *path;
static int errors;
static char line_buf[MAX_LINE + 2];
static dbgrow *dbg;
static uint64_t dbg_count;
static uint64_t dbg_room;
static int stmt_col;
static int stmt_end_col;
static int gen_dbg;
/* The register jal/jr use as the return register: -1 none seen, -2 inconsistent, else the reg. */
static int ret_reg;

/* reverse{} regions (docs/design/reverse-runtime.md). A key slot carries the 32 key bytes nfas encrypts with; for a
   literal provider those bytes are also written to data so the runtime has them. A region names the slot and a range of
   instructions, encrypted with ChaCha20 and tagged with Poly1305 at the end of assembly. */
typedef struct {
    uint64_t provider;      /* PROVIDER_LITERAL for now */
    uint8_t key[32];        /* the key nfas encrypts with */
    uint64_t arg_off;       /* set at emit: offset into data of the provider's argument (literal: the 32 key bytes) */
    uint64_t arg_len;
} keyslot;

typedef struct {
    uint64_t slot;
    uint64_t start;         /* first instruction (a pc) */
    uint64_t end;           /* one past the last */
    uint8_t tag[16];        /* Poly1305 over the ciphertext, filled at emit */
} region;

static keyslot *keyslots;
static uint64_t keyslot_count;
static uint64_t keyslot_room;
static region *regions;
static uint64_t region_count;
static uint64_t region_room;

static void fail(const char *what, const char *detail)
{
    if (detail != NULL) {
        fprintf(stderr, "%s:%d: %s: %s\n", path, line_no, what, detail);
    } else {
        fprintf(stderr, "%s:%d: %s\n", path, line_no, what);
    }
    errors = errors + 1;
}

static void *grow(void *p, uint64_t count, uint64_t size)
{
    void *q;
    if (count > (uint64_t)0x7fffffffffffffffULL / size) {
        fprintf(stderr, "%s: out of memory\n", path);
        exit(2);
    }
    q = realloc(p, (size_t)(count * size));
    if (q == NULL) {
        fprintf(stderr, "%s: out of memory\n", path);
        exit(2);
    }
    return q;
}

static void put(buffer *b, uint8_t x)
{
    if (b->len == b->cap) {
        b->cap = b->cap == 0 ? 256 : b->cap * 2;
        b->bytes = grow(b->bytes, b->cap, 1);
    }
    b->bytes[b->len] = x;
    b->len = b->len + 1;
}

static void put_le(buffer *b, uint64_t v, int n)
{
    int i;
    for (i = 0; i < n; i = i + 1) {
        put(b, (uint8_t)(v >> (8 * i)));
    }
}

static int is_ident_start(char c)
{
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' || c == '.';
}

static int is_ident(char c)
{
    return is_ident_start(c) || (c >= '0' && c <= '9');
}

static char *skip_space(char *s)
{
    while (*s == ' ' || *s == '\t' || *s == '\r') {
        s = s + 1;
    }
    return s;
}

static void trim_end(char *s)
{
    size_t n = strlen(s);
    while (n > 0 && (s[n - 1] == ' ' || s[n - 1] == '\t' || s[n - 1] == '\r' || s[n - 1] == '\n')) {
        n = n - 1;
    }
    s[n] = 0;
}

/* Ends the line at a comment, leaving a ; or # inside a string alone. */
static void strip_comment(char *s)
{
    int in_string = 0;
    while (*s != 0) {
        if (in_string && *s == '\\' && s[1] != 0) {
            s = s + 1;
        } else if (*s == '"') {
            in_string = !in_string;
        } else if (!in_string && (*s == ';' || *s == '#')) {
            *s = 0;
            return;
        }
        s = s + 1;
    }
}

static label *find_label(const char *name)
{
    uint64_t i;
    for (i = 0; i < label_count; i = i + 1) {
        if (strcmp(labels[i].name, name) == 0) {
            return &labels[i];
        }
    }
    return NULL;
}

static void define_label(const char *name, uint64_t value)
{
    size_t n;
    if (find_label(name) != NULL) {
        fail("label defined twice", name);
        return;
    }
    if (label_count == label_cap) {
        label_cap = label_cap == 0 ? 64 : label_cap * 2;
        labels = grow(labels, label_cap, sizeof(label));
    }
    n = strlen(name) + 1;
    labels[label_count].name = grow(NULL, n, 1);
    memcpy(labels[label_count].name, name, n);
    labels[label_count].value = value;
    labels[label_count].section = section;
    labels[label_count].line = line_no;
    label_count = label_count + 1;
}

/* Strict: all of s must be one number, and a value that does not fit is an error rather
   than something strtoull quietly saturates. Accepts decimal and 0x, and one leading -. */
static int parse_number(const char *s, int *negative, uint64_t *out)
{
    uint64_t v = 0;
    unsigned base = 10;
    if (*s == '-') {
        *negative = 1;
        s = s + 1;
    } else {
        *negative = 0;
    }
    if (s[0] == '0' && s[1] == 'x') {
        base = 16;
        s = s + 2;
    }
    if (*s == 0) {
        return 0;
    }
    while (*s != 0) {
        unsigned d;
        if (*s >= '0' && *s <= '9') {
            d = (unsigned)(*s - '0');
        } else if (base == 16 && *s >= 'a' && *s <= 'f') {
            d = (unsigned)(*s - 'a') + 10;
        } else if (base == 16 && *s >= 'A' && *s <= 'F') {
            d = (unsigned)(*s - 'A') + 10;
        } else {
            return 0;
        }
        if (v > (0xffffffffffffffffULL - d) / base) {
            return 0;
        }
        v = v * base + d;
        s = s + 1;
    }
    *out = v;
    return 1;
}

static int parse_reg(const char *s, uint8_t *out)
{
    int neg;
    uint64_t v;
    if (s[0] != 'r' || !parse_number(s + 1, &neg, &v) || neg || v > 15 || s[1] == '-') {
        fail("expected a register r0 to r15, got", s);
        return 0;
    }
    *out = (uint8_t)v;
    return 1;
}

/* A number or a label. Labels do not exist until the first pass has finished, so that
   pass answers 0 and only the second one reports an unknown name. */
static int parse_value(const char *s, int *negative, uint64_t *out)
{
    if (is_ident_start(*s)) {
        label *l;
        const char *p = s;
        while (*p != 0) {
            if (!is_ident(*p)) {
                fail("bad name", s);
                return 0;
            }
            p = p + 1;
        }
        *negative = 0;
        if (pass == 1) {
            *out = 0;
            return 1;
        }
        l = find_label(s);
        if (l == NULL) {
            fail("unknown label", s);
            return 0;
        }
        *out = l->value;
        return 1;
    }
    if (!parse_number(s, negative, out)) {
        fail("expected a number or a label, got", s);
        return 0;
    }
    return 1;
}

/* li, loads and stores sign-extend their 32 bits, so 0xffffffff in those means -1. Taking
   it as written would give a program a different number from the one in its source. */
static int parse_signed_imm(const char *s, uint32_t *out)
{
    int neg;
    uint64_t v;
    if (!parse_value(s, &neg, &v)) {
        return 0;
    }
    if (neg ? v > (uint64_t)(-MAX_IMM_NEG) : v > (uint64_t)MAX_IMM_POS) {
        fail("does not fit a signed 32-bit immediate", s);
        return 0;
    }
    *out = (uint32_t)(neg ? 0 - v : v);
    return 1;
}

static int parse_unsigned_imm(const char *s, uint32_t *out)
{
    int neg;
    uint64_t v;
    if (!parse_value(s, &neg, &v)) {
        return 0;
    }
    if (neg || v > MAX_U32) {
        fail("does not fit an unsigned 32-bit immediate", s);
        return 0;
    }
    *out = (uint32_t)v;
    return 1;
}

static int parse_size(const char *s, uint64_t *out)
{
    int neg;
    if (!parse_number(s, &neg, out) || neg) {
        fail("expected a size, got", s);
        return 0;
    }
    return 1;
}

/* Splits at commas, in place. Returns how many operands there are, or -1. */
static int split_operands(char *s, char **out, int max)
{
    int n = 0;
    s = skip_space(s);
    if (*s == 0) {
        return 0;
    }
    while (1) {
        char *comma;
        if (n == max) {
            return -1;
        }
        out[n] = s;
        n = n + 1;
        comma = strchr(s, ',');
        if (comma == NULL) {
            trim_end(s);
            return n;
        }
        *comma = 0;
        trim_end(s);
        s = skip_space(comma + 1);
    }
}

static void note_cap(uint32_t c)
{
    uint64_t i;
    for (i = 0; i < cap_count; i = i + 1) {
        if (caps[i] == c) {
            return;
        }
    }
    if (cap_count == cap_room) {
        cap_room = cap_room == 0 ? 16 : cap_room * 2;
        caps = grow(caps, cap_room, sizeof(uint32_t));
    }
    caps[cap_count] = c;
    cap_count = cap_count + 1;
}

static void record_dbg(uint64_t instr)
{
    if (!gen_dbg || pass != 2) {
        return;
    }
    if (dbg_count == dbg_room) {
        dbg_room = dbg_room == 0 ? 256 : dbg_room * 2;
        dbg = grow(dbg, dbg_room, sizeof(dbgrow));
    }
    dbg[dbg_count].instr = instr;
    dbg[dbg_count].line = line_no;
    dbg[dbg_count].col = stmt_col;
    dbg[dbg_count].end_col = stmt_end_col;
    dbg_count = dbg_count + 1;
}

static void emit(int op, uint8_t a, uint8_t b, uint8_t c, uint32_t imm)
{
    record_dbg(code.len / 8);
    put(&code, (uint8_t)op);
    put(&code, a);
    put(&code, b);
    put(&code, c);
    put_le(&code, imm, 4);
}

static void instruction(const op_info *info, char *rest)
{
    char *arg[4];
    uint8_t a = 0;
    uint8_t b = 0;
    uint8_t c = 0;
    uint32_t imm = 0;
    int ok = 1;
    int want;
    int n = split_operands(rest, arg, 4);

    switch (info->shape) {
    case S_A: want = 1; break;
    case S_A_IMM: want = 2; break;
    case S_AB: want = 2; break;
    case S_ABC: want = 3; break;
    case S_ABCD: want = 4; break;
    case S_AB_IMM: want = 3; break;
    case S_TARGET: want = 1; break;
    case S_A_TARGET: want = 2; break;
    default: want = 1; break;
    }
    if (n != want) {
        fail("wrong number of operands for", info->name);
        return;
    }
    switch (info->shape) {
    case S_A:
        ok = parse_reg(arg[0], &a);
        break;
    case S_A_IMM:
        ok = parse_reg(arg[0], &a) && parse_signed_imm(arg[1], &imm);
        break;
    case S_AB:
        ok = parse_reg(arg[0], &a) && parse_reg(arg[1], &b);
        break;
    case S_ABC:
        ok = parse_reg(arg[0], &a) && parse_reg(arg[1], &b) && parse_reg(arg[2], &c);
        break;
    case S_ABCD: {
        uint8_t d = 0; /* the else register, carried in the immediate */
        ok = parse_reg(arg[0], &a) && parse_reg(arg[1], &b) && parse_reg(arg[2], &c) && parse_reg(arg[3], &d);
        imm = d;
        break;
    }
    case S_AB_IMM:
        ok = parse_reg(arg[0], &a) && parse_reg(arg[1], &b) && parse_signed_imm(arg[2], &imm);
        break;
    case S_TARGET:
        ok = parse_unsigned_imm(arg[0], &imm);
        break;
    case S_A_TARGET:
        ok = parse_reg(arg[0], &a) && parse_unsigned_imm(arg[1], &imm);
        break;
    default:
        ok = parse_unsigned_imm(arg[0], &imm);
        if (ok) {
            note_cap(imm);
            if (info->op == 65) {
                uses_hostio = 1;
            }
        }
        break;
    }
    if (ok) {
        if (info->op >= 96) {
            needs_modules = needs_modules | 1; /* a float instruction: the f64 module */
        }
        /* jal rA / jr rA name the return register; note it for the debug frame record. */
        if ((info->op == 50 || info->op == 51) && pass == 2) {
            if (ret_reg == -1) {
                ret_reg = a;
            } else if (ret_reg != a) {
                ret_reg = -2;
            }
        }
        emit(info->op, a, b, c, imm);
    }
}

/* ---- The v128 module ---- */

static int parse_vreg(const char *s, uint8_t *out)
{
    int neg;
    uint64_t v;
    if (s[0] != 'v' || !parse_number(s + 1, &neg, &v) || neg || v > 15 || s[1] == '-') {
        fail("expected a vector register v0 to v15, got", s);
        return 0;
    }
    *out = (uint8_t)v;
    return 1;
}

/* A small constant: a shift count, a lane or a shuffle selector, below limit. */
static int parse_small(const char *s, uint32_t limit, uint32_t *out)
{
    if (!parse_unsigned_imm(s, out)) {
        return 0;
    }
    if (*out >= limit) {
        fail("out of range for this instruction:", s);
        return 0;
    }
    return 1;
}

static const char *const INT_LANES[] = {"i8x16", "i16x8", "i32x4", "i64x2"};
static const char *const FLT_LANES[] = {"f32x4", "f64x2"};
static const char *const INT_V[] = {"vadd", "vsub", "vmul", "vshl", "vshr", "vsra", "veq", "vlts", "vltu"};
static const char *const FLT_V[] = {"vadd", "vsub", "vmul", "vdiv", "vsqrt", "vlt", "vle", "veq"};
static const char *const BIT_V[] = {"vand", "vor", "vxor", "vandn", "vsel"};

static int find(const char *const *names, int n, const char *s)
{
    int i;
    for (i = 0; i < n; i = i + 1) {
        if (strcmp(names[i], s) == 0) {
            return i;
        }
    }
    return -1;
}

/* An instruction of the v128 module, or 0 if name is not one. The lane type is a suffix after a dot; imm holds the operation in
   byte 0, the lane type in byte 1, and a count, lane or selector in byte 2. */
static int vector_instruction(const char *name, char *rest)
{
    char base[32];
    const char *dot = strchr(name, '.');
    const char *suffix = dot ? dot + 1 : "";
    char *arg[4];
    uint8_t a = 0, b = 0, c = 0;
    uint32_t n = 0, imm = 0;
    int op = 0, f0 = 0, f1 = 0, ok = 1, args, k, e0 = errors;
    size_t len = dot ? (size_t)(dot - name) : strlen(name);
    if (len >= sizeof base) {
        return 0;
    }
    memcpy(base, name, len);
    base[len] = 0;
    if (base[0] != 'v' && strcmp(base, "splat") != 0 && strcmp(base, "extract") != 0 && strcmp(base, "insert") != 0 &&
        strcmp(base, "shuf") != 0 && strcmp(base, "swz") != 0) {
        return 0;
    }
    args = split_operands(rest, arg, 4);
    if (section != SEC_CODE) {
        fail("instruction outside .code:", name);
        return 1;
    }
    if ((k = find(INT_LANES, 4, suffix)) >= 0 && (f0 = find(INT_V, 9, base)) >= 0) {
        int shift = f0 >= 3 && f0 <= 5;
        op = 128;
        f1 = k;
        if (f0 == 2 && k != 1 && k != 2) {
            fail("vmul has only the lane types i16x8 and i32x4:", name);
            return 1;
        }
        if (args != 3) {
            fail("wrong number of operands for", name);
            return 1;
        }
        ok = parse_vreg(arg[0], &a) && parse_vreg(arg[1], &b) &&
             (shift ? parse_small(arg[2], 8u << k, &n) : parse_vreg(arg[2], &c));
    } else if ((k = find(FLT_LANES, 2, suffix)) >= 0 && (f0 = find(FLT_V, 8, base)) >= 0) {
        op = 129;
        f1 = k;
        if (args != (f0 == 4 ? 2 : 3)) {
            fail("wrong number of operands for", name);
            return 1;
        }
        ok = parse_vreg(arg[0], &a) && parse_vreg(arg[1], &b) && (f0 == 4 || parse_vreg(arg[2], &c));
    } else if (dot == NULL && (f0 = find(BIT_V, 5, base)) >= 0) {
        op = 130;
        if (args != 3) {
            fail("wrong number of operands for", name);
            return 1;
        }
        ok = parse_vreg(arg[0], &a) && parse_vreg(arg[1], &b) && parse_vreg(arg[2], &c);
    } else if (dot == NULL && strcmp(base, "vmov") == 0) {
        op = 131;
        ok = args == 2 && parse_vreg(arg[0], &a) && parse_vreg(arg[1], &b);
    } else if ((k = find(INT_LANES, 4, suffix)) >= 0 && strcmp(base, "splat") == 0) {
        op = 131; f0 = 1; f1 = k;
        ok = args == 2 && parse_vreg(arg[0], &a) && parse_reg(arg[1], &b);
    } else if ((k = find(INT_LANES, 4, suffix)) >= 0 && strcmp(base, "extract") == 0) {
        op = 131; f0 = 2; f1 = k;
        ok = args == 3 && parse_reg(arg[0], &a) && parse_vreg(arg[1], &b) && parse_small(arg[2], 16u >> k, &n);
    } else if ((k = find(INT_LANES, 4, suffix)) >= 0 && strcmp(base, "insert") == 0) {
        op = 131; f0 = 3; f1 = k;
        ok = args == 3 && parse_vreg(arg[0], &a) && parse_reg(arg[1], &b) && parse_small(arg[2], 16u >> k, &n);
    } else if (dot == NULL && strcmp(base, "shuf") == 0) {
        op = 131; f0 = 4;
        ok = args == 3 && parse_vreg(arg[0], &a) && parse_vreg(arg[1], &b) && parse_small(arg[2], 256, &n);
    } else if (dot == NULL && strcmp(base, "swz") == 0) {
        op = 131; f0 = 5;
        ok = args == 3 && parse_vreg(arg[0], &a) && parse_vreg(arg[1], &b) && parse_vreg(arg[2], &c);
    } else if (dot == NULL && (strcmp(base, "vload") == 0 || strcmp(base, "vstore") == 0)) {
        op = base[1] == 'l' ? 132 : 133;
        ok = args == 3 && parse_vreg(arg[0], &a) && parse_reg(arg[1], &b) && parse_signed_imm(arg[2], &imm);
        if (ok) {
            needs_modules = needs_modules | 4;
            emit(op, a, b, 0, imm);
        }
        if (!ok && errors == e0) {
            fail("wrong operands for", name);
        }
        return 1;
    } else {
        return 0;
    }
    if (!ok) {
        if (errors == e0) {
            fail("wrong operands for", name);
        }
        return 1;
    }
    needs_modules = needs_modules | 4;           /* the v128 module */
    if (op == 129) {
        needs_modules = needs_modules | 1;       /* vector floats need f64 as well */
    }
    emit(op, a, b, c, (uint32_t)f0 | ((uint32_t)f1 << 8) | (n << 16));
    return 1;
}

static void ascii(char *s)
{
    size_t n;
    s = skip_space(s);
    trim_end(s);
    n = strlen(s);
    if (n < 2 || s[0] != '"' || s[n - 1] != '"') {
        fail("expected a quoted string", s);
        return;
    }
    s[n - 1] = 0;
    s = s + 1;
    while (*s != 0) {
        char ch = *s;
        if (ch == '"') {
            fail("unescaped quote in a string", NULL);
            return;
        }
        if (ch == '\\') {
            s = s + 1;
            switch (*s) {
            case 'n': ch = '\n'; break;
            case 't': ch = '\t'; break;
            case '0': ch = 0; break;
            case '\\': ch = '\\'; break;
            case '"': ch = '"'; break;
            default:
                fail("unknown escape in a string", NULL);
                return;
            }
        }
        put(&data, (uint8_t)ch);
        s = s + 1;
    }
}

static int hexval(char ch)
{
    if (ch >= '0' && ch <= '9') return ch - '0';
    if (ch >= 'a' && ch <= 'f') return ch - 'a' + 10;
    if (ch >= 'A' && ch <= 'F') return ch - 'A' + 10;
    return -1;
}

/* A literal key given inline as hex:<64 hex digits>, into 32 bytes. */
static int parse_hexkey(const char *s, uint8_t out[32])
{
    int i;
    if (strncmp(s, "hex:", 4) != 0) {
        return 0;
    }
    s = s + 4;
    for (i = 0; i < 32; i = i + 1) {
        int hi = hexval(s[2 * i]);
        int lo = hexval(s[2 * i + 1]);
        if (hi < 0 || lo < 0) {
            return 0;
        }
        out[i] = (uint8_t)(hi * 16 + lo);
    }
    return s[64] == 0;   /* exactly 64 digits */
}

/* A key file written by nfkeygen: exactly 32 bytes, nothing else. */
static int read_keyfile(const char *p, uint8_t out[32])
{
    FILE *f = fopen(p, "rb");
    size_t n;
    int extra;
    if (f == NULL) {
        return 0;
    }
    n = fread(out, 1, 32, f);
    extra = fgetc(f) != EOF;
    fclose(f);
    return n == 32 && !extra;
}

/* .keyslot SLOT, PROVIDER, SRC [, ARG] — declares key slot SLOT (next in order). Only the literal provider is
   supported here; the host-resolved providers (env/file/prompt/server/token) await their capability numbers and the
   loader's resolution, and nfas never encrypts a 'from' region. SRC is hex:<64> or a key-file path. */
static void keyslot_directive(char **arg, int n)
{
    uint64_t slot;
    int neg;
    uint8_t key[32];
    if (n < 3) {
        fail("usage: .keyslot SLOT, PROVIDER, SRC [, ARG]", NULL);
        return;
    }
    if (!parse_number(arg[0], &neg, &slot) || neg) {
        fail("expected a slot number, got", arg[0]);
        return;
    }
    if (slot != keyslot_count) {
        fail("key slots must be declared in order from 0; expected the next slot", arg[0]);
        return;
    }
    if (strcmp(arg[1], "literal") != 0) {
        if (strcmp(arg[1], "env") == 0 || strcmp(arg[1], "file") == 0 || strcmp(arg[1], "prompt") == 0 ||
            strcmp(arg[1], "server") == 0 || strcmp(arg[1], "token") == 0 || strcmp(arg[1], "from") == 0) {
            fail("only the literal provider is supported so far; this one needs the loader", arg[1]);
        } else {
            fail("unknown key provider", arg[1]);
        }
        return;
    }
    if (n > 3) {
        fail("the literal provider takes no argument", arg[3]);
        return;
    }
    if (parse_hexkey(arg[2], key)) {
        /* ok */
    } else if (read_keyfile(arg[2], key)) {
        /* ok */
    } else {
        fail("literal key must be hex:<64 hex digits> or a 32-byte key file", arg[2]);
        return;
    }
    if (keyslot_count == keyslot_room) {
        keyslot_room = keyslot_room == 0 ? 8 : keyslot_room * 2;
        keyslots = grow(keyslots, keyslot_room, sizeof(keyslot));
    }
    keyslots[keyslot_count].provider = PROVIDER_LITERAL;
    memcpy(keyslots[keyslot_count].key, key, 32);
    keyslots[keyslot_count].arg_off = 0;
    keyslots[keyslot_count].arg_len = 0;
    keyslot_count = keyslot_count + 1;
}

/* .reverse SLOT, START, END — the instructions [START, END) are a region, encrypted under key slot SLOT. START and
   END are code labels or instruction indices. */
static void reverse_directive(char **arg, int n)
{
    uint64_t slot, start, end;
    int neg;
    if (n != 3) {
        fail("usage: .reverse SLOT, START, END", NULL);
        return;
    }
    if (!parse_number(arg[0], &neg, &slot) || neg) {
        fail("expected a slot number, got", arg[0]);
        return;
    }
    if (!parse_value(arg[1], &neg, &start) || neg || !parse_value(arg[2], &neg, &end) || neg) {
        return;   /* parse_value already reported */
    }
    if (slot >= keyslot_count) {
        fail("no such key slot; declare it with .keyslot first", arg[0]);
        return;
    }
    if (region_count == region_room) {
        region_room = region_room == 0 ? 8 : region_room * 2;
        regions = grow(regions, region_room, sizeof(region));
    }
    regions[region_count].slot = slot;
    regions[region_count].start = start;
    regions[region_count].end = end;
    region_count = region_count + 1;
}

static void directive(const char *name, char *rest)
{
    /* Static, to keep the stack frame small. */
    static char *arg[256];
    int n;
    int i;
    uint64_t v;
    if (strcmp(name, ".code") == 0 || strcmp(name, ".data") == 0) {
        if (*skip_space(rest) != 0) {
            fail("takes no operands:", name);
        }
        section = strcmp(name, ".code") == 0 ? SEC_CODE : SEC_DATA;
        return;
    }
    if (strcmp(name, ".ascii") == 0) {
        if (section != SEC_DATA) {
            fail("data outside .data:", name);
            return;
        }
        ascii(rest);
        return;
    }
    n = split_operands(rest, arg, 256);
    if (n < 0) {
        fail("too many operands for", name);
        return;
    }
    if (strcmp(name, ".mem") == 0 || strcmp(name, ".io") == 0 || strcmp(name, ".zero") == 0) {
        if (n != 1 || !parse_size(arg[0], &v)) {
            if (n != 1) {
                fail("takes one size:", name);
            }
            return;
        }
        if (strcmp(name, ".mem") == 0) {
            mem_size = v;
            mem_set = 1;
        } else if (strcmp(name, ".io") == 0) {
            io_cap = v;
        } else {
            uint64_t k;
            if (section != SEC_DATA) {
                fail("data outside .data:", name);
                return;
            }
            if (v > 0x40000000ULL) {
                fail(".zero larger than 1 GiB; use .mem and leave memory zero", NULL);
                return;
            }
            for (k = 0; k < v; k = k + 1) {
                put(&data, 0);
            }
        }
        return;
    }
    if (strcmp(name, ".byte") == 0 || strcmp(name, ".quad") == 0) {
        int width = strcmp(name, ".byte") == 0 ? 1 : 8;
        if (section != SEC_DATA) {
            fail("data outside .data:", name);
            return;
        }
        if (n == 0) {
            fail("needs at least one value:", name);
            return;
        }
        for (i = 0; i < n; i = i + 1) {
            int neg;
            if (!parse_value(arg[i], &neg, &v)) {
                return;
            }
            if (width == 1 && (neg ? v > 128 : v > 255)) {
                fail("does not fit a byte", arg[i]);
                return;
            }
            if (neg && v > 0x8000000000000000ULL) {
                fail("does not fit 64 bits", arg[i]);
                return;
            }
            put_le(&data, neg ? 0 - v : v, width);
        }
        return;
    }
    if (strcmp(name, ".keyslot") == 0) {
        keyslot_directive(arg, n);
        return;
    }
    if (strcmp(name, ".reverse") == 0) {
        reverse_directive(arg, n);
        return;
    }
    fail("unknown directive", name);
}

static void statement(char *s)
{
    char *start = s;
    char saved;
    size_t i;
    const op_info *info = NULL;
    while (is_ident(*s)) {
        s = s + 1;
    }
    saved = *s;
    if (saved != 0 && saved != ' ' && saved != '\t') {
        fail("cannot read", start);
        return;
    }
    *s = 0;
    if (saved != 0) {
        s = s + 1;
    }
    if (start[0] == '.') {
        directive(start, s);
        return;
    }
    for (i = 0; i < sizeof(OPS) / sizeof(OPS[0]); i = i + 1) {
        if (strcmp(OPS[i].name, start) == 0) {
            info = &OPS[i];
        }
    }
    if (info == NULL && vector_instruction(start, s)) {
        return;
    }
    if (info == NULL) {
        fail("unknown instruction", start);
        return;
    }
    if (section != SEC_CODE) {
        fail("instruction outside .code:", start);
        return;
    }
    instruction(info, s);
}

static void assemble_line(char *s)
{
    strip_comment(s);
    s = skip_space(s);
    trim_end(s);
    /* Any number of labels, then at most one statement. */
    while (is_ident_start(*s)) {
        char *end = s;
        while (is_ident(*end)) {
            end = end + 1;
        }
        if (*end != ':') {
            break;
        }
        *end = 0;
        if (pass == 1) {
            if (s[0] == '.') {
                fail("a label cannot start with a dot:", s);
            } else {
                define_label(s, section == SEC_CODE ? code.len / 8 : data.len);
            }
        }
        s = skip_space(end + 1);
    }
    if (*s != 0) {
        stmt_col = (int)(s - line_buf) + 1;
        stmt_end_col = stmt_col + (int)strlen(s);
        statement(s);
    }
}

static void run_pass(FILE *in)
{
    rewind(in);
    line_no = 0;
    ret_reg = -1;
    section = SEC_CODE;
    code.len = 0;
    data.len = 0;
    cap_count = 0;
    uses_hostio = 0;
    mem_set = 0;
    mem_size = 0;
    io_cap = 0;
    keyslot_count = 0;
    region_count = 0;
    while (fgets(line_buf, sizeof(line_buf), in) != NULL) {
        line_no = line_no + 1;
        if (strlen(line_buf) > MAX_LINE) {
            fail("line too long", NULL);
            return;
        }
        assemble_line(line_buf);
        if (errors > 20) {
            return;
        }
    }
    if (ferror(in)) {
        fprintf(stderr, "%s: read error\n", path);
        errors = errors + 1;
    }
}

static void sort_caps(void)
{
    uint64_t i;
    for (i = 1; i < cap_count; i = i + 1) {
        uint32_t x = caps[i];
        uint64_t j = i;
        while (j > 0 && caps[j - 1] > x) {
            caps[j] = caps[j - 1];
            j = j - 1;
        }
        caps[j] = x;
    }
}

/* The reference .nfdbg sidecar (debug/nfdbg-format.md): a file record, a run-length line table,
   and a fun record per code label. No var or frame records: hand-written assembly has no typed
   locals and no fixed calling convention. Returns 0, or an exit code on a write failure. */
static int write_dbg(const char *out_path)
{
    char *dbg_path;
    FILE *out;
    uint64_t i;
    uint64_t j;
    int prev_line = -1;
    int prev_col = -1;
    int prev_end = -1;
    size_t n = strlen(out_path);

    dbg_path = grow(NULL, n + 7, 1);
    memcpy(dbg_path, out_path, n);
    memcpy(dbg_path + n, ".nfdbg", 7);
    out = fopen(dbg_path, "wb");
    if (out == NULL) {
        perror(dbg_path);
        free(dbg_path);
        return 2;
    }
    fprintf(out, "nfdbg 1\n");
    fprintf(out, "producer nfas 1\n");
    fprintf(out, "target code_len %llu\n", (unsigned long long)(code.len / 8));
    fprintf(out, "file 0 %s\n", path);
    for (i = 0; i < dbg_count; i = i + 1) {
        if (dbg[i].line == prev_line && dbg[i].col == prev_col && dbg[i].end_col == prev_end) {
            continue;
        }
        fprintf(out, "line %llu 0 %d %d %d %d\n", (unsigned long long)dbg[i].instr, dbg[i].line, dbg[i].col,
                dbg[i].line, dbg[i].end_col);
        prev_line = dbg[i].line;
        prev_col = dbg[i].col;
        prev_end = dbg[i].end_col;
    }
    /* fun records from code labels, in ascending entry order; hi is the next label's entry. */
    for (i = 0; i < label_count; i = i + 1) {
        uint64_t hi;
        if (labels[i].section != SEC_CODE) {
            continue;
        }
        hi = code.len / 8;
        for (j = 0; j < label_count; j = j + 1) {
            if (labels[j].section == SEC_CODE && labels[j].value > labels[i].value && labels[j].value < hi) {
                hi = labels[j].value;
            }
        }
        fprintf(out, "fun %llu %llu %llu 0 %d %s\n", (unsigned long long)labels[i].value,
                (unsigned long long)labels[i].value, (unsigned long long)hi, labels[i].line, labels[i].name);
    }
    /* The call convention, when the code makes calls: jal/jr through a register. A single register
       across every jal and jr is the return register; a mix leaves it to the debugger to read each
       jal/jr. Code with no jal/jr declares no frame. */
    if (ret_reg >= 0) {
        fprintf(out, "frame convention=jal ret_reg=%d\n", ret_reg);
    } else if (ret_reg == -2) {
        fprintf(out, "frame convention=jal\n");
    }
    if (fclose(out) != 0) {
        perror(dbg_path);
        remove(dbg_path);
        free(dbg_path);
        return 2;
    }
    free(dbg_path);
    return 0;
}

/* After both passes: place each literal key in data, sort and check the regions, then encrypt each region's
   instructions (ChaCha20, nonce = the region's index in the sorted table) and tag the ciphertext (Poly1305).
   nonce byte layout, the i DIV 8 / (i MOD 8)*8 split, and encrypt-then-MAC are the confirmed convention; the
   Poly1305 one-time key comes from a reserved ChaCha20 counter, as encryption uses counters from 0 up. */
static void finalize_reverse(void)
{
    uint64_t i, j;
    uint64_t n_inst = code.len / 8;
    uint64_t prev_end = 0;

    for (i = 0; i < keyslot_count; i = i + 1) {
        if (keyslots[i].provider == PROVIDER_LITERAL) {
            keyslots[i].arg_off = data.len;
            keyslots[i].arg_len = 32;
            for (j = 0; j < 32; j = j + 1) {
                put(&data, keyslots[i].key[j]);
            }
        }
    }

    for (i = 1; i < region_count; i = i + 1) {
        region x = regions[i];
        uint64_t k = i;
        while (k > 0 && regions[k - 1].start > x.start) {
            regions[k] = regions[k - 1];
            k = k - 1;
        }
        regions[k] = x;
    }
    for (i = 0; i < region_count; i = i + 1) {
        if (regions[i].start >= regions[i].end || regions[i].end > n_inst) {
            fprintf(stderr, "%s: a .reverse range is empty or past the code\n", path);
            errors = errors + 1;
            return;
        }
        if (regions[i].start < prev_end) {
            fprintf(stderr, "%s: .reverse regions overlap\n", path);
            errors = errors + 1;
            return;
        }
        prev_end = regions[i].end;
    }

    for (i = 0; i < region_count; i = i + 1) {
        uint8_t nonce[12];
        uint8_t ks[64];
        uint8_t pblock[64];
        uint64_t slot = regions[i].slot;
        uint64_t start = regions[i].start;
        uint64_t rlen = regions[i].end - start;
        uint64_t idx;
        for (j = 0; j < 12; j = j + 1) {
            nonce[j] = 0;
        }
        nonce[0] = (uint8_t)(i);
        nonce[1] = (uint8_t)(i >> 8);
        nonce[2] = (uint8_t)(i >> 16);
        nonce[3] = (uint8_t)(i >> 24);
        for (idx = 0; idx < rlen; idx = idx + 1) {
            uint64_t base = (start + idx) * 8;
            uint64_t off = (idx % 8) * 8;
            if (idx % 8 == 0) {
                nf_chacha20_block(keyslots[slot].key, (uint32_t)(idx / 8), nonce, ks);
            }
            for (j = 0; j < 8; j = j + 1) {
                code.bytes[base + j] ^= ks[off + j];
            }
        }
        nf_chacha20_block(keyslots[slot].key, 0xFFFFFFFFU, nonce, pblock);
        nf_poly1305(pblock, &code.bytes[start * 8], rlen * 8, regions[i].tag);
    }
}

int main(int argc, char **argv)
{
    FILE *in;
    FILE *out;
    const char *out_path = NULL;
    buffer file = {NULL, 0, 0};
    uint64_t i;
    nf_limits lim;
    nf_image img;
    int r;

    if ((argc == 4 || argc == 5) && strcmp(argv[2], "-o") == 0) {
        path = argv[1];
        out_path = argv[3];
        if (argc == 5) {
            if (strcmp(argv[4], "-g") == 0) {
                gen_dbg = 1;
            } else {
                fprintf(stderr, "usage: nfas input.nfahr -o output.nfb [-g]\n");
                return 2;
            }
        }
    } else {
        fprintf(stderr, "usage: nfas input.nfahr -o output.nfb [-g]\n");
        return 2;
    }
    in = fopen(path, "r");
    if (in == NULL) {
        perror(path);
        return 2;
    }
    pass = 1;
    run_pass(in);
    if (errors == 0) {
        pass = 2;
        run_pass(in);
    }
    fclose(in);
    if (errors != 0) {
        return 1;
    }
    line_no = 0;
    if (region_count > 0) {
        finalize_reverse();
        if (errors != 0) {
            return 1;
        }
    }
    if (!mem_set) {
        mem_size = data.len;
    }
    if (data.len > mem_size) {
        fail("the data does not fit in .mem", NULL);
    }
    if (uses_hostio && io_cap == 0) {
        fail("hostio needs a buffer: add .io with the largest transfer", NULL);
    }
    if (errors != 0) {
        return 1;
    }
    sort_caps();

    put_le(&file, 0x4841464EULL, 4);
    put_le(&file, region_count > 0 ? 2 : 1, 4);
    put_le(&file, code.len / 8, 8);
    put_le(&file, mem_size, 8);
    put_le(&file, io_cap, 8);
    put_le(&file, cap_count, 8);
    put_le(&file, data.len, 8);
    put_le(&file, needs_modules, 8);
    if (region_count > 0) {
        put_le(&file, region_count, 8);     /* @56 */
        put_le(&file, keyslot_count, 8);    /* @64 */
    }
    for (i = 0; i < cap_count; i = i + 1) {
        put_le(&file, caps[i], 4);
    }
    if (region_count > 0) {
        uint64_t b;
        for (i = 0; i < region_count; i = i + 1) {
            put_le(&file, regions[i].start, 8);
            put_le(&file, regions[i].end, 8);
            put_le(&file, regions[i].slot, 8);
            for (b = 0; b < 16; b = b + 1) {
                put(&file, regions[i].tag[b]);
            }
            put_le(&file, 0, 8);            /* reserved */
        }
        for (i = 0; i < keyslot_count; i = i + 1) {
            put_le(&file, keyslots[i].provider, 8);
            put_le(&file, keyslots[i].arg_off, 8);
            put_le(&file, keyslots[i].arg_len, 8);
        }
    }
    for (i = 0; i < code.len; i = i + 1) {
        put(&file, code.bytes[i]);
    }
    for (i = 0; i < data.len; i = i + 1) {
        put(&file, data.bytes[i]);
    }
    lim.max_code = 0xffffffffffffffffULL;
    lim.max_mem = 0xffffffffffffffffULL;
    lim.max_io = 0xffffffffffffffffULL;
    lim.max_caps = 0xffffffffffffffffULL;
    lim.allow_modules = 0xffffffffffffffffULL;
    r = nf_parse(file.bytes, file.len, &lim, &img);
    if (r != NF_FILE_OK) {
        fprintf(stderr, "%s: internal error: the loader rejected this output with %d\n", path, r);
        return 3;
    }

    /* Every step checked, so a full disk cannot leave a short file looking like success. */
    out = fopen(out_path, "wb");
    if (out == NULL) {
        perror(out_path);
        return 2;
    }
    if (fwrite(file.bytes, 1, (size_t)file.len, out) != (size_t)file.len) {
        perror(out_path);
        fclose(out);
        remove(out_path);
        return 2;
    }
    if (fclose(out) != 0) {
        perror(out_path);
        remove(out_path);
        return 2;
    }
    if (gen_dbg) {
        r = write_dbg(out_path);
        if (r != 0) {
            return r;
        }
    }
    return 0;
}
