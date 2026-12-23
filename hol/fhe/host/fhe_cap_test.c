/* Self-contained decrypt-checked test of the FHE host capability (src/lib.rs).
 * Drives the @host opcodes directly against libnf_fhe_host.a — no VM, no CakeML —
 * and checks that REVEAL returns the cleartext the proved lowering would compute.
 * Exercises INPUT_SECRET, CONST, BIN(mul), ADD, MULCONST, BIN(ltu), SELECT, REVEAL
 * with cert-bound widening (u8 inputs -> u16 product -> u32). */
#include <stdint.h>
#include <stdio.h>

extern uint64_t nf_fhe_init(void);
extern uint64_t nf_fhe_host(uint64_t r1, uint64_t r2);
extern uint64_t nf_fhe_fault(void);

/* r1 = opcode<<56 | width<<48 | sub<<40 | handle_a(32b); r2 = handle_b / immediate */
#define OP(o, w, sub, a1) \
  (((uint64_t)(o) << 56) | ((uint64_t)(w) << 48) | ((uint64_t)(sub) << 40) | (uint64_t)(a1))

enum { CONST = 1, INPUT_SECRET = 2, ADD = 3, MULCONST = 4, BIN = 5, SELECT = 7, REVEAL = 8 };
enum { W8 = 1, W16 = 2, W32 = 4 };
enum { B_MUL = 1, B_LTU = 7 };

static int fails = 0;
static void check(const char *name, uint64_t got, uint64_t want) {
  if (got == want)
    printf("ok   %-20s = %llu\n", name, (unsigned long long)got);
  else {
    printf("FAIL %-20s = %llu (want %llu)\n", name, (unsigned long long)got,
           (unsigned long long)want);
    fails++;
  }
}

int main(void) {
  nf_fhe_init();
  uint64_t a = nf_fhe_host(OP(INPUT_SECRET, W8, 0, 0), 50);              /* h0 = enc 50 */
  uint64_t b = nf_fhe_host(OP(INPUT_SECRET, W8, 0, 0), 37);              /* h1 = enc 37 */
  uint64_t p = nf_fhe_host(OP(BIN, W16, B_MUL, a), b);                   /* h2 = 50*37  */
  uint64_t k = nf_fhe_host(OP(CONST, W16, 0, 0), 7);                     /* h3 = 7      */
  uint64_t s = nf_fhe_host(OP(ADD, W16, 0, p), k);                       /* h4 = 1857   */
  uint64_t d = nf_fhe_host(OP(MULCONST, W32, 0, s), 2);                  /* h5 = 3714   */
  uint64_t lt = nf_fhe_host(OP(BIN, W8, B_LTU, a), b);                   /* h6 = 50<37  */
  uint64_t sel = nf_fhe_host(OP(SELECT, W8, 0, lt), ((uint64_t)a << 32) | b); /* h7 */

  check("50*37", nf_fhe_host(OP(REVEAL, 0, 0, p), 0), 1850);
  check("(50*37+7)*2", nf_fhe_host(OP(REVEAL, 0, 0, d), 0), 3714);
  check("ltu 50<37", nf_fhe_host(OP(REVEAL, 0, 0, lt), 0), 0);
  check("select(0?50:37)", nf_fhe_host(OP(REVEAL, 0, 0, sel), 0), 37);

  /* widen-only: comparing the u16 product p at width W8 would narrow -> must ERR, not truncate. */
  uint64_t narrowed = nf_fhe_host(OP(BIN, W8, B_LTU, p), b);
  check("narrow-reject ERR", narrowed, (uint64_t)-1);
  check("narrow-reject fault", nf_fhe_fault(), 1);
  /* out-of-band fault: a good REVEAL reports no fault (so ERR is distinguishable from a real value). */
  nf_fhe_host(OP(REVEAL, 0, 0, p), 0);
  check("good-reveal no-fault", nf_fhe_fault(), 0);

  if (fails == 0) {
    printf("\nALL PASS\n");
    return 0;
  }
  printf("\n%d FAILED\n", fails);
  return 1;
}
