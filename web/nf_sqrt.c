/* The square root instruction's arithmetic, on its own as it was when the VM was proved, where it was the one step taken on
   trust. Built for WebAssembly, __builtin_sqrt is f64.sqrt, which WebAssembly defines as IEEE 754's correctly rounded square
   root, as fsqrt asks. web/test/run.sh runs the float vectors on the WebAssembly build too. */
#ifdef __COMPCERT__
#define NF_SQRT __builtin_fsqrt
#else
#define NF_SQRT __builtin_sqrt
#endif

double nf_sqrt_raw(double x);

double nf_sqrt_raw(double x)
{
    return NF_SQRT(x);
}
