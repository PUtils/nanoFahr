#include <stdio.h>
#include <stdint.h>
typedef union { double d; uint64_t u; } du;
typedef union { float f; uint32_t u; } fu;
#define CANON 0x7FF8000000000000ULL
#ifdef __COMPCERT__
#define SQRT(x) __builtin_fsqrt(x)
#else
#define SQRT(x) __builtin_sqrt(x)
#endif
static uint64_t rs = 88172645463325252ULL;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static void mix(uint64_t *h, uint64_t v) { *h = (*h ^ v) * 0x100000001B3ULL; *h ^= *h >> 29; }
/* the integer definitions proposed for the machine */
static uint64_t ftoi(uint64_t x) {
  uint64_t e = (x >> 52) & 2047, m = x & 0xFFFFFFFFFFFFFULL, neg = x >> 63, v;
  if (e == 2047 && m != 0) return 0;
  if (e < 1023) return 0;
  if (e >= 1023 + 63) return neg ? 0x8000000000000000ULL : 0x7FFFFFFFFFFFFFFFULL;
  m |= 1ULL << 52;
  e = e - 1023;
  v = e >= 52 ? m << (e - 52) : m >> (52 - e);
  return neg ? (uint64_t)0 - v : v;
}
static int isnan_b(uint64_t x) { return (x & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL; }
static int feq(uint64_t a, uint64_t b) { if (isnan_b(a) || isnan_b(b)) return 0; if (a == b) return 1; return ((a | b) << 1) == 0; }
static int flt(uint64_t a, uint64_t b) {
  uint64_t sa = a >> 63, sb = b >> 63;
  if (isnan_b(a) || isnan_b(b)) return 0;
  if (((a | b) << 1) == 0) return 0;
  if (sa != sb) return sa > sb;
  return sa ? a > b : a < b;
}
int main(void) {
  uint64_t hs = 1, hi = 1, hc = 1, hsn = 0; uint64_t badc = 0, badi = 0; long i;
  for (i = 0; i < 3000000; i = i + 1) {
    du a, b, r; uint64_t k = rnd() % 4;
    a.u = rnd(); b.u = k == 0 ? a.u : rnd();
    if (k == 1) { a.u = (a.u & 0x800FFFFFFFFFFFFFULL) | ((1023 + rnd() % 80) << 52); }
    if (rnd() % 16 == 0) a.u = rnd() % 2 ? 0x8000000000000000ULL : 0;
    if (rnd() % 16 == 0) b.u = rnd() % 2 ? 0x8000000000000000ULL : 0x7FF8000000000000ULL;
    r.d = SQRT(a.d); if ((r.u & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) { r.u = CANON; hsn++; } mix(&hs, r.u);
    mix(&hi, ftoi(a.u));
    if (a.d > -9.0e18 && a.d < 9.0e18 && ftoi(a.u) != (uint64_t)(int64_t)a.d) badi++;
    mix(&hc, (uint64_t)flt(a.u, b.u) + 2 * (uint64_t)feq(a.u, b.u));
    if (flt(a.u, b.u) != (a.d < b.d) || feq(a.u, b.u) != (a.d == b.d)) badc++;
  }
  printf("sqrt %016llx nans %llu\n", (unsigned long long)hs, (unsigned long long)hsn);
  printf("integer ftoi %016llx\n", (unsigned long long)hi);
  printf("integer flt feq %016llx\n", (unsigned long long)hc);
  printf("integer ftoi against the C cast: %llu differ\n", (unsigned long long)badi);
  printf("integer compare against the C comparison: %llu differ\n", (unsigned long long)badc);
  return 0;
}
