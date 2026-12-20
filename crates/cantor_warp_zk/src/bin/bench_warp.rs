#![forbid(unsafe_code)]

//! Executable benchmark & OS Peak RSS target for Track B Phase 1 (`cantor_warp_zk`).
//!
//! Modes:
//!   bench_warp --mode noop
//!   bench_warp --mode whir --log-n 16|20 --regime rom128|qrom85|qrom128-32b|qrom128-48b [--tamper]
//!   bench_warp --mode warp-ivc --log-n 16|20|24 --tower 8|9 [--chunk-ntt]

use std::env;
use std::time::Instant;

use cantor_warp_zk::cantor_tower::{F8, F9};
use cantor_warp_zk::warp_ivc::{prove_warp_ivc_mt, verify_warp_ivc_decider};
use cantor_warp_zk::whir_streaming::{
    prove_whir_streaming_mt, run_active_tamper_suite, verify_whir_streaming, WhirConfig, WhirProof,
    WhirRegime,
};

fn run_whir<const D: usize, F: cantor_warp_zk::cantor_tower::CantorExt>(
    cfg: &WhirConfig,
    run_tamper: bool,
    threads: usize,
) {
    let salt = [0xA5u8; 32];
    let t0 = Instant::now();
    let proof = prove_whir_streaming_mt::<D, F>(cfg, 0x2026_0753, &salt, threads);
    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let raw = proof.to_bytes();
    let proof_bytes = raw.len();
    let proof_kb = (proof_bytes as f64) / 1024.0;

    let t1 = Instant::now();
    let decoded = WhirProof::<D, F>::from_bytes(&raw).expect("proof wire decode failed");
    let verified = verify_whir_streaming::<D, F>(cfg, &decoded).is_ok();
    let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;
    assert!(verified, "Honest WHIR proof failed verification!");

    let (qs, w_per_round, union_bits) = cfg.query_and_pow_schedule();
    let (tamper_rej, tamper_tot) = if run_tamper {
        let (r, t, _) = run_active_tamper_suite::<D, F>(cfg, &proof);
        assert_eq!(r, t, "Active tamper escaped verification!");
        (r, t)
    } else {
        (0, 0)
    };

    let q_str: Vec<String> = qs.iter().map(|q| q.to_string()).collect();
    println!(
        "{{\"mode\":\"whir\",\"regime\":\"{:?}\",\"log_n\":{},\"tower\":{},\"digest_bytes\":{},\"threads\":{},\"fold_b\":{},\"rate_shift_dr\":{},\"v_stop\":{},\"rounds\":{},\"w_per_round\":{},\"union_bits\":{},\"q_schedule\":[{}],\"proof_bytes\":{},\"proof_kb\":{:.2},\"prove_ms\":{:.2},\"verify_ms\":{:.3},\"honest_verified\":{},\"tamper_rejected\":{},\"tamper_total\":{}}}",
        cfg.regime,
        cfg.log_n,
        F::TOWER_LEVEL,
        D,
        threads,
        cfg.fold_b,
        cfg.rate_shift_dr,
        cfg.v_stop,
        qs.len(),
        w_per_round,
        union_bits,
        q_str.join(","),
        proof_bytes,
        proof_kb,
        prove_ms,
        verify_ms,
        verified,
        tamper_rej,
        tamper_tot,
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut mode = String::from("noop");
    let mut log_n: usize = 16;
    let mut regime = String::from("rom128");
    let mut tower: usize = 8;
    let mut threads: usize = 1;
    let mut run_tamper = false;
    let mut chunk_ntt = false;

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                i += 1;
                mode = args[i].clone();
            }
            "--log-n" => {
                i += 1;
                log_n = args[i].parse().expect("invalid --log-n");
            }
            "--regime" => {
                i += 1;
                regime = args[i].clone();
            }
            "--tower" => {
                i += 1;
                tower = args[i].parse().expect("invalid --tower");
            }
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("invalid --threads");
            }
            "--tamper" => {
                run_tamper = true;
            }
            "--chunk-ntt" => {
                chunk_ntt = true;
            }
            other => {
                panic!("Unknown arg: {}", other);
            }
        }
        i += 1;
    }

    match mode.as_str() {
        "noop" => {
            println!("{{\"mode\":\"noop\",\"ok\":true}}");
        }
        "whir" => match regime.as_str() {
            "rom128" => {
                let cfg = WhirConfig::for_regime(WhirRegime::Rom128, log_n);
                run_whir::<32, F8>(&cfg, run_tamper, threads);
            }
            "qrom85" => {
                let cfg = WhirConfig::for_regime(WhirRegime::Qrom85, log_n);
                run_whir::<32, F8>(&cfg, run_tamper, threads);
            }
            "qrom128-32b" => {
                let cfg = WhirConfig::for_regime(WhirRegime::Qrom128_32B, log_n);
                run_whir::<32, F9>(&cfg, run_tamper, threads);
            }
            "qrom128-48b" => {
                let cfg = WhirConfig::for_regime(WhirRegime::Qrom128_48B, log_n);
                run_whir::<48, F9>(&cfg, run_tamper, threads);
            }
            other => panic!("Unknown regime: {}", other),
        },
        "warp-ivc" => {
            let salt = [0x5Au8; 32];
            let t0 = Instant::now();
            match tower {
                8 => {
                    let (rcpt, acc) =
                        prove_warp_ivc_mt::<32, F8>(log_n, 4, 0x2026_2166, &salt, chunk_ntt, threads);
                    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
                    let t1 = Instant::now();
                    let ok = verify_warp_ivc_decider::<32, F8>(&rcpt, &acc);
                    let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;
                    assert!(ok, "WARP-IVC Tower 8 verification failed!");
                    println!(
                        "{{\"mode\":\"warp-ivc\",\"log_n\":{},\"tower\":8,\"digest_bytes\":32,\"threads\":{},\"chunks\":{},\"receipt_bytes\":{},\"prove_ms\":{:.2},\"verify_ms\":{:.3},\"honest_verified\":{}}}",
                        log_n, threads, rcpt.num_chunks, rcpt.serialized_bytes(), prove_ms, verify_ms, ok
                    );
                }
                9 => {
                    let (rcpt, acc) =
                        prove_warp_ivc_mt::<48, F9>(log_n, 4, 0x2026_2166, &salt, chunk_ntt, threads);
                    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
                    let t1 = Instant::now();
                    let ok = verify_warp_ivc_decider::<48, F9>(&rcpt, &acc);
                    let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;
                    assert!(ok, "WARP-IVC Tower 9 verification failed!");
                    println!(
                        "{{\"mode\":\"warp-ivc\",\"log_n\":{},\"tower\":9,\"digest_bytes\":48,\"threads\":{},\"chunks\":{},\"receipt_bytes\":{},\"prove_ms\":{:.2},\"verify_ms\":{:.3},\"honest_verified\":{}}}",
                        log_n, threads, rcpt.num_chunks, rcpt.serialized_bytes(), prove_ms, verify_ms, ok
                    );
                }
                other => panic!("Unsupported tower: {}", other),
            }
        }
        other => panic!("Unknown mode: {}", other),
    }
}
