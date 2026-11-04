#include <stdint.h>
union nf_bits { uint64_t u; double d; };
uint64_t nf_fadd(uint64_t x, uint64_t y)
{
    union nf_bits b;
    double dx;
    double dy;
    double v;
    uint64_t r;
    b.u = x;
    dx = b.d;
    b.u = y;
    dy = b.d;
    v = dx + dy;
    b.d = v;
    r = b.u;
    if ((r & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) {
        return 0x7FF8000000000000ULL;
    }
    return r;
}
