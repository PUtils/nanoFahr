/* The square root instruction's arithmetic, on its own because it is the one step of the VM
   the proofs take on trust: VST cannot reason about an inlined builtin, so it sees this as an
   external function that returns CompCert's Float.sqrt, and that is stated, not proved. CompCert
   defines the builtin as exactly that. See TRUST.md. A CPU with no square root instruction, like
   qemu-ppc's default, needs a software version of this file, tested against the same vectors. */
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
