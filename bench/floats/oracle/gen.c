#include <stdio.h>
#include <stdint.h>
typedef union { double d; uint64_t u; } du;
static uint64_t rs = 88172645463325252ULL;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static const uint64_t SP[] = {0, 0x8000000000000000ULL, 1, 0x8000000000000001ULL, 0x000FFFFFFFFFFFFFULL, 0x0010000000000000ULL, 0x3FF0000000000000ULL, 0xBFF0000000000000ULL, 0x7FEFFFFFFFFFFFFFULL, 0x7FF0000000000000ULL, 0xFFF0000000000000ULL, 0x7FF8000000000000ULL, 0xFFF8000000000001ULL, 0x7FF0000000000001ULL};
static uint64_t pick(void){ uint64_t r=rnd(); switch(r%6){case 0: return SP[(r>>8)%14]; case 1: return rnd()&0x800FFFFFFFFFFFFFULL; case 2: return (rnd()&0x800FFFFFFFFFFFFFULL)|((uint64_t)(1023+(r>>8)%70-35)<<52); default: return rnd();}}
int main(void){ long i; for(i=0;i<60000;i++){ du a,b,r; int op=i%5; a.u=pick(); b.u=pick();
 switch(op){case 0:r.d=a.d+b.d;break;case 1:r.d=a.d-b.d;break;case 2:r.d=a.d*b.d;break;case 3:r.d=a.d/b.d;break;default:r.d=__builtin_fsqrt(a.d);b.u=0;}
 if(r.d!=r.d) r.u=0x7FF8000000000000ULL; printf("%d %llx %llx %llx\n",op,(unsigned long long)a.u,(unsigned long long)b.u,(unsigned long long)r.u);} return 0;}
