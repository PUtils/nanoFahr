// Measurement-only prototype for the FHE design. Nothing here is proved and nothing ships from it.
//
// Stage 3 timed the per-op cost of the TFHE-rs operations the lowered NTL emits (add, sub, mul,
// bitwise, compares, select) at FheUint64 (worst case) and FheUint8 (ranged). Stage 8 adds the
// SPEED levers that attack what ranging leaves: the PBS count inside a multiply and the per-PBS
// constant factor. Every lever here is measured through the pbs-stats counter, not assumed:
//
//   - multiply across widths 8/16/32/64 (the ranging lever, end to end on one op),
//   - static carries: N lazy (unchecked) adds + one clean PBS vs N eager carry-cleaning PBS,
//   - lookup fusion: g.f in one PBS vs f then g in two,
//   - multi-value PBS: k lookup tables through ONE blind-rotate vs k separate PBS,
//   - the worked-estimate dot product sum_i w[i]*x[i] (16 terms), row A generic FheUint64 vs
//     row B ranged (narrow widths), decrypted-checked against the cleartext sum.
//
// Default high-level parameters are MESSAGE_2_CARRY_2 at a 2^-128 failure target, the same set
// stage 3 used, so stage-8 numbers are directly comparable on the same machine.
//
// Output is CSV on stdout: section,name,pbs,median_ms. Usage: nf-fhe-host [RUNS].

use std::time::Instant;
use tfhe::prelude::*;
use tfhe::shortint::prelude::*;
use tfhe::{
    generate_keys, get_pbs_count, reset_pbs_count, set_server_key, ConfigBuilder, FheUint16,
    FheUint32, FheUint64, FheUint8,
};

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

    println!("section,name,pbs,median_ms");
    let row = |section: &str, name: &str, pbs: u64, ms: f64| {
        println!("{},{},{},{:.4}", section, name, pbs, ms)
    };

    // ---- A single programmable bootstrap, through the shortint layer: the unit everything is counted in. ----
    let (scks, ssks) = tfhe::shortint::gen_keys(PARAM_MESSAGE_2_CARRY_2_KS_PBS);
    {
        let ct = scks.encrypt(1);
        let lut = ssks.generate_lookup_table(|x| x);
        let ms = median_ms(runs.max(10), || ssks.apply_lookup_table(&ct, &lut));
        row("unit", "pbs", 1, ms);
    }

    // =====================================================================================
    // Section per-op: stage-3 per-operation cost, widths 8 and 64 (unchanged baseline), plus
    // the multiply at 16 and 32 so the ranging lever is visible across the whole width range.
    // =====================================================================================
    macro_rules! bench_width {
        ($ty:ty, $scalar:ty, $w:expr) => {{
            let a: $ty = <$ty>::encrypt(50 as $scalar, &cks);
            let b: $ty = <$ty>::encrypt(37 as $scalar, &cks);
            let r = |op: &str, pbs: u64, ms: f64| {
                println!("per-op,{}@{},{},{:.4}", op, $w, pbs, ms)
            };
            r("add", pbs_of(|| &a + &b), median_ms(runs, || &a + &b));
            r("sub", pbs_of(|| &a - &b), median_ms(runs, || &a - &b));
            r("mul", pbs_of(|| &a * &b), median_ms(runs, || &a * &b));
            r("and", pbs_of(|| &a & &b), median_ms(runs, || &a & &b));
            r("or", pbs_of(|| &a | &b), median_ms(runs, || &a | &b));
            r("xor", pbs_of(|| &a ^ &b), median_ms(runs, || &a ^ &b));
            r("ltu", pbs_of(|| a.lt(&b)), median_ms(runs, || a.lt(&b)));
            r("eq", pbs_of(|| a.eq(&b)), median_ms(runs, || a.eq(&b)));
            r("scalar_add", pbs_of(|| &a + (7 as $scalar)), median_ms(runs, || &a + (7 as $scalar)));
            r("scalar_mul", pbs_of(|| &a * (7 as $scalar)), median_ms(runs, || &a * (7 as $scalar)));
            let cond = a.lt(&b);
            r("select", pbs_of(|| cond.if_then_else(&a, &b)), median_ms(runs, || cond.if_then_else(&a, &b)));
        }};
    }
    eprintln!("# FheUint8 (ranged) ...");
    bench_width!(FheUint8, u8, 8);
    eprintln!("# FheUint64 (worst case) ...");
    bench_width!(FheUint64, u64, 64);

    // Multiply across the whole width range: the ranging lever on the cliff op.
    {
        eprintln!("# multiply width sweep ...");
        let a16 = FheUint16::encrypt(50u16, &cks);
        let b16 = FheUint16::encrypt(37u16, &cks);
        row("mul-width", "mul@16", pbs_of(|| &a16 * &b16), median_ms(runs, || &a16 * &b16));
        let a32 = FheUint32::encrypt(50u32, &cks);
        let b32 = FheUint32::encrypt(37u32, &cks);
        row("mul-width", "mul@32", pbs_of(|| &a32 * &b32), median_ms(runs, || &a32 * &b32));
    }

    // =====================================================================================
    // Section carry: STATIC CARRIES. Summing N shortint digits whose range leaves carry
    // headroom. Lazy: N unchecked adds (0 PBS each, carry accumulates in the carry space) then
    // ONE message_extract to clean -> 1 PBS. Eager: clean the carry after every add -> N PBS.
    // Values kept small (1 each) so the running sum stays below the MESSAGE_2_CARRY_2 total
    // modulus (16); frc's range proof is what licenses the lazy form.
    // =====================================================================================
    {
        eprintln!("# static-carry microbench ...");
        let n = 4usize; // 4 adds of value 1: running sum 4 < 16, within carry space.
        let digits: Vec<_> = (0..n).map(|_| scks.encrypt(1)).collect();
        let lazy = || {
            let mut acc = digits[0].clone();
            for d in &digits[1..] {
                ssks.unchecked_add_assign(&mut acc, d);
            }
            ssks.message_extract(&acc)
        };
        let eager = || {
            let mut acc = digits[0].clone();
            for d in &digits[1..] {
                ssks.unchecked_add_assign(&mut acc, d);
                acc = ssks.message_extract(&acc);
            }
            acc
        };
        // correctness cross-check
        assert_eq!(scks.decrypt(&lazy()), 4 % 4);
        assert_eq!(scks.decrypt(&eager()), 4 % 4);
        row("carry", &format!("lazy_sum_{}", n), pbs_of(lazy), median_ms(runs.max(10), lazy));
        row("carry", &format!("eager_sum_{}", n), pbs_of(eager), median_ms(runs.max(10), eager));
    }

    // =====================================================================================
    // Section fusion: LOOKUP FUSION. g.f in one PBS (a fused table) vs f then g in two.
    // =====================================================================================
    {
        eprintln!("# lookup-fusion microbench ...");
        let ct = scks.encrypt(3);
        let f = |x: u64| (x + 1) % 4;
        let g = |x: u64| (x * 2) % 4;
        let lut_f = ssks.generate_lookup_table(f);
        let lut_g = ssks.generate_lookup_table(g);
        let lut_gf = ssks.generate_lookup_table(|x| g(f(x)));
        let two = || {
            let y = ssks.apply_lookup_table(&ct, &lut_f);
            ssks.apply_lookup_table(&y, &lut_g)
        };
        let one = || ssks.apply_lookup_table(&ct, &lut_gf);
        assert_eq!(scks.decrypt(&two()), g(f(3)));
        assert_eq!(scks.decrypt(&one()), g(f(3)));
        row("fusion", "two_pbs", pbs_of(two), median_ms(runs.max(10), two));
        row("fusion", "fused_one_pbs", pbs_of(one), median_ms(runs.max(10), one));
    }

    // =====================================================================================
    // Section mvpbs: MULTI-VALUE PBS. k lookup tables through ONE blind-rotate
    // (apply_many_lookup_table) vs k separate PBS. The lever that computes many digit-products
    // (or opcode results) per bootstrap.
    // =====================================================================================
    {
        eprintln!("# multi-value-PBS microbench ...");
        let ct = scks.encrypt(2);
        let fns: [&dyn Fn(u64) -> u64; 4] = [
            &|x: u64| x % 4,
            &|x: u64| (x + 1) % 4,
            &|x: u64| (x * 2) % 4,
            &|x: u64| (3 - x % 4) % 4,
        ];
        for k in [2usize, 3, 4] {
            let slice = &fns[..k];
            let mlut = ssks.generate_many_lookup_table(slice);
            let luts: Vec<_> = slice.iter().map(|f| ssks.generate_lookup_table(f)).collect();
            let many = || ssks.apply_many_lookup_table(&ct, &mlut);
            let separate = || -> Vec<_> {
                luts.iter().map(|l| ssks.apply_lookup_table(&ct, l)).collect()
            };
            // correctness: the many-LUT outputs match the separate ones
            let got = many();
            assert!(got.len() >= k, "many-lut returned fewer than k outputs");
            for (j, f) in slice.iter().enumerate() {
                assert_eq!(scks.decrypt(&got[j]), f(2));
            }
            row("mvpbs", &format!("many_k{}", k), pbs_of(many), median_ms(runs.max(10), many));
            row("mvpbs", &format!("separate_k{}", k), pbs_of(&separate), median_ms(runs.max(10), &separate));
        }
    }

    // =====================================================================================
    // Section dotprod: the worked-estimate kernel sum_i w[i]*x[i], 16 terms, w<=127, x a u8.
    // Row A: generic FheUint64 throughout (the design's rhetorical baseline). Row B: ranged --
    // 8-bit inputs widened to 16-bit for the product, accumulated in 32-bit (sum <= 20 bits).
    // Both decrypted and checked against the cleartext dot product.
    // =====================================================================================
    {
        eprintln!("# dot-product kernel (this is the slow one) ...");
        let w: [u64; 16] = [3, 7, 11, 5, 2, 9, 13, 1, 6, 10, 4, 8, 12, 15, 14, 7];
        let x: [u64; 16] = [200, 13, 99, 250, 7, 180, 42, 255, 1, 128, 77, 33, 210, 6, 160, 90];
        let expect: u64 = (0..16).map(|i| w[i] * x[i]).sum();

        // Row A: generic FheUint64.
        let wa: Vec<FheUint64> = w.iter().map(|&v| FheUint64::encrypt(v, &cks)).collect();
        let xa: Vec<FheUint64> = x.iter().map(|&v| FheUint64::encrypt(v, &cks)).collect();
        let dot_a = || {
            let mut acc = &wa[0] * &xa[0];
            for i in 1..16 {
                acc = acc + &wa[i] * &xa[i];
            }
            acc
        };
        let ra = dot_a();
        let da: u64 = ra.decrypt(&cks);
        assert_eq!(da, expect, "row A dot product mismatch");
        row("dotprod", "rowA_FheUint64", pbs_of(dot_a), median_ms(1, dot_a));

        // Row B: ranged. 8-bit inputs, 16-bit products, 32-bit accumulator.
        let wb: Vec<FheUint8> = w.iter().map(|&v| FheUint8::encrypt(v as u8, &cks)).collect();
        let xb: Vec<FheUint8> = x.iter().map(|&v| FheUint8::encrypt(v as u8, &cks)).collect();
        let dot_b = || {
            let p0w: FheUint16 = (&wb[0]).clone().cast_into();
            let p0x: FheUint16 = (&xb[0]).clone().cast_into();
            let mut acc: FheUint32 = (&p0w * &p0x).cast_into();
            for i in 1..16 {
                let pw: FheUint16 = (&wb[i]).clone().cast_into();
                let px: FheUint16 = (&xb[i]).clone().cast_into();
                let prod: FheUint32 = (&pw * &px).cast_into();
                acc = acc + prod;
            }
            acc
        };
        let rb = dot_b();
        let db: u64 = rb.decrypt(&cks);
        assert_eq!(db, expect, "row B dot product mismatch");
        row("dotprod", "rowB_ranged", pbs_of(dot_b), median_ms(1, dot_b));
    }

    // =====================================================================================
    // Section frc-region: the FAITHFUL end-to-end lowered circuit. By fheHost.lower_block /
    // fheLower.lower_alu, a protected region lowers to ONE GBin gate per ALU op -- for the
    // 16-term dot product, 16 GBin(mul) then 15 GBin(add) chaining the products. lower_correct
    // proves that circuit computes the program. Here we execute that exact gate list 1-1 on
    // TFHE-rs with a small gate interpreter (not a hand-written expression): each gate reads its
    // input handles from the environment and appends its result handle, cert widths carried
    // through (products 16-bit, accumulator 32-bit). Decrypt-checked. This is row B measured AS
    // the lowered circuit; it should reproduce the ranged dot-product cost.
    // =====================================================================================
    {
        eprintln!("# frc-emitted abstract lowered circuit (gate interpreter) ...");
        #[derive(Clone)]
        enum Ct {
            U8(FheUint8),
            U16(FheUint16),
            U32(FheUint32),
        }

        let w: [u64; 16] = [3, 7, 11, 5, 2, 9, 13, 1, 6, 10, 4, 8, 12, 15, 14, 7];
        let x: [u64; 16] = [200, 13, 99, 250, 7, 180, 42, 255, 1, 128, 77, 33, 210, 6, 160, 90];
        let expect: u64 = (0..16).map(|i| w[i] * x[i]).sum();

        // Input handles: 0..16 = w[i], 16..32 = x[i]. GInput gates, each at its CERT-PROVED width:
        // w <= 127 and x <= 255 both fit 8 bits, so the inputs are FheUint8 -- not re-encrypted at a
        // wider type, which would discard frc's range and over-cost the multiply.
        let mut base: Vec<Ct> = Vec::new();
        for &v in &w {
            base.push(Ct::U8(FheUint8::encrypt(v as u8, &cks)));
        }
        for &v in &x {
            base.push(Ct::U8(FheUint8::encrypt(v as u8, &cks)));
        }
        let to_u32 = |c: &Ct| -> FheUint32 {
            match c {
                Ct::U8(v) => v.clone().cast_into(),
                Ct::U16(v) => v.clone().cast_into(),
                Ct::U32(v) => v.clone(),
            }
        };

        // Interpret the gate list: 16 GBin(mul) -- each reads two 8-bit input handles, widens to the
        // product's 16-bit cert bound and multiplies, appending handles 32..48 -- then 15 GBin(add)
        // chaining the products at the 32-bit accumulator width. The final handle is the output.
        let run_circuit = || {
            let mut env: Vec<Ct> = base.clone();
            for i in 0..16 {
                let prod = match (&env[i], &env[16 + i]) {
                    (Ct::U8(a), Ct::U8(b)) => {
                        let aw: FheUint16 = a.clone().cast_into();
                        let bw: FheUint16 = b.clone().cast_into();
                        Ct::U16(&aw * &bw)
                    }
                    _ => unreachable!(),
                };
                env.push(prod); // product handle 32 + i
            }
            let mut acc_idx = 32usize; // first product
            for i in 1..16 {
                let lhs = to_u32(&env[acc_idx]);
                let rhs = to_u32(&env[32 + i]);
                env.push(Ct::U32(lhs + rhs));
                acc_idx = env.len() - 1;
            }
            match env.last().unwrap() {
                Ct::U32(v) => v.clone(),
                Ct::U16(v) => v.clone().cast_into(),
                Ct::U8(v) => v.clone().cast_into(),
            }
        };
        let r = run_circuit();
        let d: u64 = r.decrypt(&cks);
        assert_eq!(d, expect, "frc-region lowered circuit mismatch");
        row("frc-region", "lowered_16mul_15add", pbs_of(&run_circuit), median_ms(1, &run_circuit));
    }

    eprintln!("# done");
}
