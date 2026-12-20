#![forbid(unsafe_code)]

//! Dudect Constant-Time Statistical Timing Harness for Track B Phase 1 (`cantor_warp_zk`).
//!
//! Runs symmetric Welch's t-test (`>= 50,000` samples/target, pre-packaged interleaved Class 0 /
//! Class 1 inputs outside the timed region, `std::hint::black_box`, threshold `|t| < 4.5`) across:
//!   1. `tower7_gf2p128_mul`
//!   2. `tower7_gf2p128_inv`
//!   3. `tower8_gf2p256_mul`
//!   4. `tower8_gf2p256_inv`
//!   5. `tower9_gf2p512_mul`
//!   6. `tower9_gf2p512_inv`
//!   7. `zk_zero_sum_blinder_eval`

use std::hint::black_box;
use std::time::Instant;

use cantor_warp_zk::cantor_ntt::ZkZeroSumBlinder;
use cantor_warp_zk::cantor_tower::{gf2p128_inv, gf2p128_mul, F8, F9};

const SAMPLES_PER_TARGET: usize = 50_000;
const BATCH_ITERS: usize = 4;
const THRESHOLD_ABS_T: f64 = 4.5;

fn splitmix64(st: &mut u64) -> u64 {
    *st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *st;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn rand_u128(st: &mut u64) -> u128 {
    (splitmix64(st) as u128) | ((splitmix64(st) as u128) << 64)
}

fn rand_f8(st: &mut u64) -> F8 {
    F8 { lo: rand_u128(st), hi: rand_u128(st) }
}

fn rand_f9(st: &mut u64) -> F9 {
    F9 { lo: rand_f8(st), hi: rand_f8(st) }
}

fn welch_t(c0: &[f64], c1: &[f64]) -> f64 {
    let n0 = c0.len() as f64;
    let n1 = c1.len() as f64;
    let m0 = c0.iter().sum::<f64>() / n0;
    let m1 = c1.iter().sum::<f64>() / n1;
    let v0 = c0.iter().map(|x| (x - m0) * (x - m0)).sum::<f64>() / (n0 - 1.0);
    let v1 = c1.iter().map(|x| (x - m1) * (x - m1)).sum::<f64>() / (n1 - 1.0);
    let denom = (v0 / n0 + v1 / n1).sqrt();
    if denom == 0.0 { 0.0 } else { (m0 - m1) / denom }
}

fn cropped_welch_t(c0: &[f64], c1: &[f64]) -> (f64, f64, f64, f64) {
    let mut all: Vec<f64> = Vec::with_capacity(c0.len() + c1.len());
    all.extend_from_slice(c0);
    all.extend_from_slice(c1);
    all.sort_by(|a, b| a.total_cmp(b));
    let p95 = all[(all.len() * 95) / 100];
    let f0: Vec<f64> = c0.iter().copied().filter(|&x| x <= p95).collect();
    let f1: Vec<f64> = c1.iter().copied().filter(|&x| x <= p95).collect();
    let m0 = f0.iter().sum::<f64>() / (f0.len() as f64);
    let m1 = f1.iter().sum::<f64>() / (f1.len() as f64);
    (welch_t(&f0, &f1), welch_t(c0, c1), m0, m1)
}

struct TargetResult {
    label: &'static str,
    samples: usize,
    t_cropped: f64,
    abs_t: f64,
    t_raw: f64,
    c0_mean_ns: f64,
    c1_mean_ns: f64,
    passed: bool,
}

fn run_target<I, F>(label: &'static str, classes: &[u8], inputs: &[I], mut kernel: F) -> TargetResult
where
    F: FnMut(&I) -> u64,
{
    let mut c0 = Vec::with_capacity(classes.len() / 2);
    let mut c1 = Vec::with_capacity(classes.len() / 2);
    // Warmup
    let mut sink = 0u64;
    for i in 0..256 {
        sink ^= black_box(kernel(black_box(&inputs[i])));
    }
    black_box(sink);

    for (idx, &cls) in classes.iter().enumerate() {
        let inp = black_box(&inputs[idx]);
        let t0 = Instant::now();
        let mut acc = 0u64;
        for _ in 0..BATCH_ITERS {
            acc ^= kernel(black_box(inp));
        }
        let dt = t0.elapsed().as_nanos() as f64 / (BATCH_ITERS as f64);
        black_box(acc);
        if cls == 0 {
            c0.push(dt);
        } else {
            c1.push(dt);
        }
    }
    let (t_crop, t_raw, m0, m1) = cropped_welch_t(&c0, &c1);
    let abs_t = t_crop.abs();
    TargetResult {
        label,
        samples: classes.len(),
        t_cropped: t_crop,
        abs_t,
        t_raw,
        c0_mean_ns: m0,
        c1_mean_ns: m1,
        passed: abs_t < THRESHOLD_ABS_T,
    }
}

fn main() {
    let mut st = 0x2026_1220_CAFE_BABEu64;
    let mut classes = Vec::with_capacity(SAMPLES_PER_TARGET);
    for _ in 0..SAMPLES_PER_TARGET {
        classes.push((splitmix64(&mut st) & 1) as u8);
    }

    let mut results = Vec::new();

    // 1. Tower 7 GF(2^128) mul (fixed sparse/zero vs random dense)
    let inp_t7_mul: Vec<(u128, u128)> = classes
        .iter()
        .map(|&c| {
            if c == 0 {
                (0u128, 0x0000_0000_0000_0001u128)
            } else {
                (rand_u128(&mut st), rand_u128(&mut st))
            }
        })
        .collect();
    results.push(run_target("tower7_gf2p128_mul", &classes, &inp_t7_mul, |&(a, b)| {
        let r = gf2p128_mul(a, b);
        (r as u64) ^ ((r >> 64) as u64)
    }));

    // 2. Tower 7 GF(2^128) inv (0 vs random nonzero)
    let inp_t7_inv: Vec<u128> = classes
        .iter()
        .map(|&c| if c == 0 { 0u128 } else { rand_u128(&mut st) | 1 })
        .collect();
    results.push(run_target("tower7_gf2p128_inv", &classes, &inp_t7_inv, |&a| {
        let r = gf2p128_inv(a);
        (r as u64) ^ ((r >> 64) as u64)
    }));

    // 3. Tower 8 GF(2^256) mul
    let inp_t8_mul: Vec<(F8, F8)> = classes
        .iter()
        .map(|&c| if c == 0 { (F8::ZERO, F8::ONE) } else { (rand_f8(&mut st), rand_f8(&mut st)) })
        .collect();
    results.push(run_target("tower8_gf2p256_mul", &classes, &inp_t8_mul, |&(a, b)| {
        let r = a.mul(b);
        (r.lo as u64) ^ (r.hi as u64)
    }));

    // 4. Tower 8 GF(2^256) inv (ZERO vs random nonzero)
    let inp_t8_inv: Vec<F8> = classes
        .iter()
        .map(|&c| if c == 0 { F8::ZERO } else { rand_f8(&mut st) })
        .collect();
    results.push(run_target("tower8_gf2p256_inv", &classes, &inp_t8_inv, |&a| {
        let r = a.inv();
        (r.lo as u64) ^ (r.hi as u64)
    }));

    // 5. Tower 9 GF(2^512) mul
    let inp_t9_mul: Vec<(F9, F9)> = classes
        .iter()
        .map(|&c| if c == 0 { (F9::ZERO, F9::ONE) } else { (rand_f9(&mut st), rand_f9(&mut st)) })
        .collect();
    results.push(run_target("tower9_gf2p512_mul", &classes, &inp_t9_mul, |&(a, b)| {
        let r = a.mul(b);
        (r.lo.lo as u64) ^ (r.hi.hi as u64)
    }));

    // 6. Tower 9 GF(2^512) inv (ZERO vs random nonzero)
    let inp_t9_inv: Vec<F9> = classes
        .iter()
        .map(|&c| if c == 0 { F9::ZERO } else { rand_f9(&mut st) })
        .collect();
    results.push(run_target("tower9_gf2p512_inv", &classes, &inp_t9_inv, |&a| {
        let r = a.inv();
        (r.lo.lo as u64) ^ (r.hi.hi as u64)
    }));

    // 7. ZK zero-sum blinder evaluation (secret seed A, witness=0 vs secret seed B, random witness)
    let blinder_a = ZkZeroSumBlinder::new([0x00u8; 32], 1024);
    let blinder_b = ZkZeroSumBlinder::new([0xFFu8; 32], 1024);
    let inp_zk: Vec<(u8, usize, u128, u128)> = classes
        .iter()
        .map(|&c| {
            let u = (splitmix64(&mut st) as usize) & 1023;
            if c == 0 {
                (0u8, u, 0u128, 1u128)
            } else {
                (1u8, u, rand_u128(&mut st), rand_u128(&mut st))
            }
        })
        .collect();
    let blinders = [blinder_a, blinder_b];
    results.push(run_target("zk_zero_sum_blinder_eval", &classes, &inp_zk, |&(bidx, u, w, g)| {
        let r = blinders[bidx as usize].blind_elem(u, w, g);
        (r as u64) ^ ((r >> 64) as u64)
    }));

    let max_abs_t = results.iter().map(|r| r.abs_t).fold(0.0f64, f64::max);
    let all_passed = results.iter().all(|r| r.passed);

    println!("{{");
    println!("  \"samples_per_target\": {},", SAMPLES_PER_TARGET);
    println!("  \"threshold_abs_t\": {:.1},", THRESHOLD_ABS_T);
    println!("  \"max_observed_abs_t\": {:.4},", max_abs_t);
    println!("  \"all_passed\": {},", all_passed);
    println!("  \"targets\": [");
    for (idx, r) in results.iter().enumerate() {
        let comma = if idx + 1 < results.len() { "," } else { "" };
        println!(
            "    {{\"label\":\"{}\",\"samples\":{},\"welch_t_cropped\":{:.4},\"welch_abs_t\":{:.4},\"welch_t_raw\":{:.4},\"class0_mean_ns\":{:.2},\"class1_mean_ns\":{:.2},\"passed\":{}}}{}",
            r.label, r.samples, r.t_cropped, r.abs_t, r.t_raw, r.c0_mean_ns, r.c1_mean_ns, r.passed, comma
        );
    }
    println!("  ]");
    println!("}}");

    assert!(all_passed, "Dudect CT check failed (max |t| = {:.4} >= 4.5)!", max_abs_t);
}
