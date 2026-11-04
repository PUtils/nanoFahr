#include <stdio.h>
#include <math.h>
#include <stdint.h>
typedef union { float f; uint32_t u; } fu;
int main(void){ uint32_t i=0; uint64_t n=0,bad=0; do { fu a,p,q; a.u=i; p.f=sqrtf(a.f); q.f=(float)sqrt((double)a.f); if(p.f==p.f){ n++; if(p.u!=q.u) bad++; } i=i+1; } while(i!=0); printf("every f32: sqrtf against sqrt through f64: %llu cases, %llu differ\n",(unsigned long long)n,(unsigned long long)bad); return 0; }
