/* The square root instruction's arithmetic, as web/nf_sqrt.c is for clang: Plan 9's libc sqrt. docs/plan9.md says how it is
   implemented on each architecture, and that it is IEEE 754's correctly rounded square root, as fsqrt asks. */
#include "nf9.h"

double nf_sqrt_raw(double x);

double
nf_sqrt_raw(double x)
{
	return sqrt(x);
}
