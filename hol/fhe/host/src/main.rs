// Measurement-only prototype for the FHE design's stage 3. Nothing here is proved and nothing ships from it.
//
// It times, on this machine's CPU, the TFHE-rs operations the lowered NTL emits: the integer ALU ops
// (add, sub, mul, and, or, xor), the comparisons (ltu, eq, slt), an encrypted select (the cmux a secret
// lowering needs), and the scalar forms (one operand public). Each is measured at FheUint64 (the worst
// case, a full 64-bit nanoFahr register) and at FheUint8 (the "ranged" case: frc proves a narrow width, so
// most values fit a byte). The pbs-stats feature counts the programmable bootstraps each op runs, so the
// PBS count is measured, not assumed, and a single PBS is timed on its own through the shortint layer.
//
// Default high-level parameters are MESSAGE_2_CARRY_2 at a 2^-128 failure target, the same the published
// TFHE-rs benchmarks use, so these numbers are this laptop against their server.
//
// Output is CSV on stdout: op,width,pbs,median_ms. Usage: nf-fhe-host [RUNS].

use std::time::Instant;
use tfhe::prelude::*;
use tfhe::shortint::prelude::*;
use tfhe::{generate_keys, get_pbs_count, reset_pbs_count, set_server_key, ConfigBuilder, FheUint64, FheUint8};

/// Median of `runs` timings of `f`, in milliseconds.
fn median_ms<T>(runs: usize, mut f: impl FnMut() -> T) -> f64 {
    let mut ts: Vec<f64> = Vec::with_capacity(runs);
    for _ in 0..runs {
        let t = Instant::now();
        let v = f();
        let e = t.elapsed().as_secs_f64() * 1000.0;
        std::hint::black_box(&v);
        ts.push(e);
    }
    ts.sort_by(|a, b| a.partial_cmp(b).unwrap());
    ts[ts.len() / 2]
}

/// PBS count of one evaluation of `f`, measured through the pbs-stats counter.
fn pbs_of<T>(mut f: impl FnMut() -> T) -> u64 {
    reset_pbs_count();
    let v = f();
    std::hint::black_box(&v);
    get_pbs_count()
}

fn main() {
    let runs: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(5);

    eprintln!("# nf-fhe-host: generating keys (MESSAGE_2_CARRY_2) ...");
    let config = ConfigBuilder::default().build();
    let (cks, sks) = generate_keys(config);
    set_server_key(sks);

    println!("op,width,pbs,median_ms");

    // ---- A single programmable bootstrap, through the shortint layer: the unit everything is counted in. ----
    {
        let (scks, ssks) = tfhe::shortint::gen_keys(PARAM_MESSAGE_2_CARRY_2_KS_PBS);
        let ct = scks.encrypt(1);
        let lut = ssks.generate_lookup_table(|x| x);
        let ms = median_ms(runs.max(10), || ssks.apply_lookup_table(&ct, &lut));
        println!("pbs,1,1,{:.4}", ms);
    }

    macro_rules! bench_width {
        ($ty:ty, $scalar:ty, $w:expr) => {{
            let a: $ty = <$ty>::encrypt(50 as $scalar, &cks);
            let b: $ty = <$ty>::encrypt(37 as $scalar, &cks);
            let row = |op: &str, pbs: u64, ms: f64| println!("{},{},{},{:.4}", op, $w, pbs, ms);
            row("add", pbs_of(|| &a + &b), median_ms(runs, || &a + &b));
            row("sub", pbs_of(|| &a - &b), median_ms(runs, || &a - &b));
            row("mul", pbs_of(|| &a * &b), median_ms(runs, || &a * &b));
            row("and", pbs_of(|| &a & &b), median_ms(runs, || &a & &b));
            row("or",  pbs_of(|| &a | &b), median_ms(runs, || &a | &b));
            row("xor", pbs_of(|| &a ^ &b), median_ms(runs, || &a ^ &b));
            row("ltu", pbs_of(|| a.lt(&b)), median_ms(runs, || a.lt(&b)));
            row("eq",  pbs_of(|| a.eq(&b)), median_ms(runs, || a.eq(&b)));
            row("scalar_add", pbs_of(|| &a + (7 as $scalar)), median_ms(runs, || &a + (7 as $scalar)));
            row("scalar_mul", pbs_of(|| &a * (7 as $scalar)), median_ms(runs, || &a * (7 as $scalar)));
            let cond = a.lt(&b);
            row("select", pbs_of(|| cond.if_then_else(&a, &b)), median_ms(runs, || cond.if_then_else(&a, &b)));
        }};
    }

    eprintln!("# FheUint8 (ranged) ...");
    bench_width!(FheUint8, u8, 8);
    eprintln!("# FheUint64 (worst case) ...");
    bench_width!(FheUint64, u64, 64);

    eprintln!("# done");
}
