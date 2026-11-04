/* Do floating point results agree bit for bit across targets? */
#include <stdio.h>
#include <stdint.h>
typedef union { double d; uint64_t u; } du;
typedef union { float f; uint32_t u; } fu;
#define CANON 0x7FF8000000000000ULL
static uint64_t rs = 88172645463325252ULL;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static const uint64_t SPECIAL[] = {0, 0x8000000000000000ULL, 1, 0x8000000000000001ULL, 0x000FFFFFFFFFFFFFULL,
  0x0010000000000000ULL, 0x3FF0000000000000ULL, 0xBFF0000000000000ULL, 0x7FEFFFFFFFFFFFFFULL, 0x7FF0000000000000ULL,
  0xFFF0000000000000ULL, 0x7FF8000000000000ULL, 0xFFF8000000000000ULL, 0x7FF0000000000001ULL, 0xFFF8DEADBEEF0001ULL, 0x43E0000000000000ULL, 0xC3E0000000000000ULL};
static uint64_t pick(void) {
  uint64_t r = rnd();
  switch (r % 8) {
  case 0: return SPECIAL[(r >> 8) % (sizeof(SPECIAL)/sizeof(SPECIAL[0]))];
  case 1: return rnd() & 0x800FFFFFFFFFFFFFULL; /* subnormal */
  case 2: return (rnd() & 0x800FFFFFFFFFFFFFULL) | ((uint64_t)(1023 + (r >> 8) % 70 - 35) << 52);
  default: return rnd();
  }
}
static uint64_t h_raw[9], h_can[9], nans[9];
static void mix(uint64_t *h, uint64_t v) { *h = (*h ^ v) * 0x100000001B3ULL; *h ^= *h >> 29; }
static void rec(int k, double r) {
  du x; x.d = r;
  mix(&h_raw[k], x.u);
  if ((x.u & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) { nans[k] = nans[k] + 1; x.u = CANON; }
  mix(&h_can[k], x.u);
}
static uint64_t f32_bad[4];
int main(void) {
  long i; int k;
  du a, b, c;
  for (k = 0; k < 9; k = k + 1) { h_raw[k] = h_can[k] = 0xCBF29CE484222325ULL; }
  for (i = 0; i < 3000000; i = i + 1) {
    a.u = pick(); b.u = pick();
    rec(0, a.d + b.d); rec(1, a.d - b.d); rec(2, a.d * b.d); rec(3, a.d / b.d);
    c.u = a.u; c.d = (double)(float)a.d; rec(4, c.d);
    mix(&h_raw[5], (uint64_t)(a.d < b.d) + 2*(uint64_t)(a.d <= b.d) + 4*(uint64_t)(a.d == b.d));
    mix(&h_can[5], (uint64_t)(a.d < b.d) + 2*(uint64_t)(a.d <= b.d) + 4*(uint64_t)(a.d == b.d));
    { int64_t s = (int64_t)(rnd() ^ (rnd() >> (rnd() & 63))); rec(6, (double)s); rec(7, (double)(uint64_t)s); }
    if (a.d > -9.0e18 && a.d < 9.0e18) { mix(&h_raw[8], (uint64_t)(int64_t)a.d); mix(&h_can[8], (uint64_t)(int64_t)a.d); }
    /* f32 arithmetic done in f64, then rounded, against the direct f32 operation */
    { float fa = (float)a.d, fb = (float)b.d; fu p, q;
      p.f = fa + fb; q.f = (float)((double)fa + (double)fb); if (p.f == p.f && p.u != q.u) f32_bad[0]++;
      p.f = fa - fb; q.f = (float)((double)fa - (double)fb); if (p.f == p.f && p.u != q.u) f32_bad[1]++;
      p.f = fa * fb; q.f = (float)((double)fa * (double)fb); if (p.f == p.f && p.u != q.u) f32_bad[2]++;
      p.f = fa / fb; q.f = (float)((double)fa / (double)fb); if (p.f == p.f && p.u != q.u) f32_bad[3]++;
    }
  }
  a.d = 0.0; b.d = 0.0; c.d = a.d / b.d; printf("0/0 %016llx\n", (unsigned long long)c.u);
  a.u = 0xFFF8DEADBEEF0001ULL; b.d = 1.0; c.d = a.d + b.d; printf("nan+1 %016llx\n", (unsigned long long)c.u);
  a.u = 0x7FF0000000000001ULL; c.d = a.d + b.d; printf("snan+1 %016llx\n", (unsigned long long)c.u);
  a.u = 0xFFF8DEADBEEF0001ULL; b.u = 0x7FF8000000000123ULL; c.d = a.d + b.d; printf("nan+nan %016llx\n", (unsigned long long)c.u);
  static const char *NAME[9] = {"add","sub","mul","div","f64>f32>f64","cmp","i64>f64","u64>f64","f64>i64"};
  for (k = 0; k < 9; k = k + 1) printf("%-12s raw %016llx canon %016llx nans %llu\n", NAME[k], (unsigned long long)h_raw[k], (unsigned long long)h_can[k], (unsigned long long)nans[k]);
  printf("f32 via f64 differs: add %llu sub %llu mul %llu div %llu\n", (unsigned long long)f32_bad[0], (unsigned long long)f32_bad[1], (unsigned long long)f32_bad[2], (unsigned long long)f32_bad[3]);
  return 0;
}
