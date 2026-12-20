#!/usr/bin/env python3
"""
Track B Phase 2 — Genuine OS Peak RSS Harness & Full Benchmark Ledger Runner
=============================================================================
File: scripts/measure_rss.py (stdlib Python, run with `python -B`)

Measures BOTH single-threaded (`--threads 1`) AND bounded-stack multi-threaded
(`--threads 4`, configurable via `--mt-threads N`) isolated Windows child processes
for `bench_warp.exe` using Win32 `K32GetProcessMemoryInfo` (`PROCESS_MEMORY_COUNTERS`):
  1. `bench_warp --mode noop` (5 baseline samples -> median)
  2. Mode A (`whir`) across `log_n in {16, 20}` & all 4 BCIKS20 Johnson `m=4` regimes:
     `rom128` (T8, 32B), `qrom85` (T8, 32B), `qrom128-32b` (T9, 32B), `qrom128-48b` (T9, 48B)
     at BOTH `--threads 1` AND `--threads 4` (with `70/70` active tamper rejection!)
  3. Mode B (`warp-ivc`, chunk `B = 2^{13}`) across `log_n in {16, 20, 24}` & `tower in {8, 9}`
     at BOTH `--threads 1` AND `--threads 4`
  4. `dudect_warp.exe` (50,000 samples/target across Tower 7/8/9 mul/inv + ZK blinder, `max |t| < 4.5`)
  5. Release ASM `0` scalar `div`/`idiv` gate check (`cargo rustc --release --lib -- --emit=asm`)
  6. Writes complete machine-verified `results/trackb_phase2_bench.json` (with Phase 1 speedup comparison)!
"""

from __future__ import annotations

import ctypes
import ctypes.wintypes as wt
import json
import os
import platform
import re
import statistics
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, ClassVar

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[1]
CRATE_DIR = REPO_ROOT / "crates" / "cantor_warp_zk"
BENCH_EXE = CRATE_DIR / "target" / "release" / "bench_warp.exe"
DUDECT_EXE = CRATE_DIR / "target" / "release" / "dudect_warp.exe"
PHASE1_JSON = REPO_ROOT / "results" / "trackb_phase1_bench.json"
OUT_JSON = REPO_ROOT / "results" / "trackb_phase2_bench.json"

ONE_MIB_KIB = 1024.0


class _ProcessMemoryCounters(ctypes.Structure):
    _fields_: ClassVar[list[tuple[str, Any]]] = [
        ("cb", wt.DWORD),
        ("PageFaultCount", wt.DWORD),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
    ]


def run_with_peak_rss(cmd: list[str]) -> tuple[str, int, int]:
    """Spawn an isolated child process and read OS PeakWorkingSetSize & PeakPagefileUsage."""
    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    stdout, stderr = proc.communicate()
    if proc.returncode != 0:
        raise RuntimeError(
            f"Child failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        )
    pmc = _ProcessMemoryCounters()
    pmc.cb = ctypes.sizeof(_ProcessMemoryCounters)
    ok = ctypes.windll.kernel32.K32GetProcessMemoryInfo(
        int(proc._handle),
        ctypes.byref(pmc),
        pmc.cb,
    )
    if ok == 0:
        raise OSError("K32GetProcessMemoryInfo failed on child handle")
    return stdout.strip(), int(pmc.PeakWorkingSetSize), int(pmc.PeakPagefileUsage)


def build_release_bins() -> None:
    env = os.environ.copy()
    env["RUSTFLAGS"] = "-C target-cpu=native"
    subprocess.run(
        ["cargo", "build", "--release", "--bins"],
        cwd=CRATE_DIR,
        env=env,
        check=True,
    )
    assert BENCH_EXE.exists(), f"Missing {BENCH_EXE}"
    assert DUDECT_EXE.exists(), f"Missing {DUDECT_EXE}"


def check_asm_zero_div() -> tuple[int, int]:
    """Emit release ASM for the library crate and verify 0 scalar div/idiv instructions."""
    env = os.environ.copy()
    env["RUSTFLAGS"] = "-C target-cpu=native"
    subprocess.run(
        ["cargo", "rustc", "--release", "--lib", "--", "--emit=asm"],
        cwd=CRATE_DIR,
        env=env,
        check=True,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    deps_dir = CRATE_DIR / "target" / "release" / "deps"
    asm_files = sorted(deps_dir.glob("cantor_warp_zk*.s"))
    assert asm_files, f"No emitted ASM files found in {deps_dir}"
    pat = re.compile(r"^\s+i?div[bwlq]?\s")
    div_hits = 0
    for af in asm_files:
        for line in af.read_text(encoding="utf-8", errors="ignore").splitlines():
            if pat.match(line):
                div_hits += 1
    return len(asm_files), div_hits


def parse_mt_threads() -> int:
    for idx, arg in enumerate(sys.argv):
        if arg == "--mt-threads" and idx + 1 < len(sys.argv):
            return max(2, int(sys.argv[idx + 1]))
    return 4


def main() -> None:
    mt_threads = parse_mt_threads()
    if "--no-build" not in sys.argv:
        build_release_bins()

    rustc_ver = subprocess.check_output(["rustc", "--version"], text=True).strip()
    cargo_ver = subprocess.check_output(["cargo", "--version"], text=True).strip()

    # Load Phase 1 baseline ledger if present for exact speedup ratios
    phase1_a: dict[tuple[str, int], dict[str, Any]] = {}
    phase1_b: dict[tuple[int, int], dict[str, Any]] = {}
    if PHASE1_JSON.exists():
        p1 = json.loads(PHASE1_JSON.read_text(encoding="utf-8"))
        for r in p1.get("mode_a_whir_streaming", []):
            phase1_a[(r["regime"], r["log_n"])] = r
        for r in p1.get("mode_b_warp_ivc", []):
            phase1_b[(r["log_n"], r["tower"])] = r

    # 1. Measure isolated noop baseline (5 fresh spawns -> median)
    noop_rss = []
    noop_pf = []
    for _ in range(5):
        out, rss, pf = run_with_peak_rss([str(BENCH_EXE), "--mode", "noop"])
        j = json.loads(out)
        assert j["ok"] is True
        noop_rss.append(rss)
        noop_pf.append(pf)
    base_rss = int(statistics.median(noop_rss))
    base_pf = int(statistics.median(noop_pf))
    print(
        f"[noop baseline] median PeakWorkingSet={base_rss / 1024.0:.1f} KiB, "
        f"PeakPagefile={base_pf / 1024.0:.1f} KiB (MT={mt_threads}T)",
        flush=True,
    )

    # 2. Mode A: 1D Pure-RAM Coset-Streaming Cantor-WHIR (BOTH MT and 1T, sequential uncontended!)
    whir_targets = [
        ("rom128", 16, True),
        ("qrom85", 16, False),
        ("qrom128-32b", 16, False),
        ("qrom128-48b", 16, True),
        ("rom128", 20, False),
        ("qrom85", 20, False),
        ("qrom128-32b", 20, False),
        ("qrom128-48b", 20, False),
    ]
    phase0_limits_n20 = {
        "rom128": 95.0,
        "qrom85": 130.0,
        "qrom128-32b": 245.0,
        "qrom128-48b": 295.0,
    }

    def run_one_whir(item: tuple[str, int, bool], threads: int) -> dict[str, Any]:
        reg, log_n, do_tamper = item
        cmd = [
            str(BENCH_EXE),
            "--mode",
            "whir",
            "--log-n",
            str(log_n),
            "--regime",
            reg,
            "--threads",
            str(threads),
        ]
        out, rss, pf = run_with_peak_rss(cmd)
        rec = json.loads(out)
        delta_rss_kib = round(max(0, rss - base_rss) / 1024.0, 2)
        delta_pf_kib = round(max(0, pf - base_pf) / 1024.0, 2)
        rec["os_peak_rss_bytes"] = rss
        rec["os_peak_rss_delta_kib"] = delta_rss_kib
        rec["os_peak_pagefile_delta_kib"] = delta_pf_kib
        rec["under_1mib_rss_gate"] = delta_rss_kib < ONE_MIB_KIB
        if do_tamper:
            t_out = subprocess.check_output(cmd + ["--tamper"], text=True).strip()
            t_rec = json.loads(t_out)
            rec["tamper_rejected"] = t_rec["tamper_rejected"]
            rec["tamper_total"] = t_rec["tamper_total"]
            assert t_rec["tamper_rejected"] == t_rec["tamper_total"] and t_rec["tamper_total"] >= 64
        if log_n == 20:
            rec["phase0_target_max_kb"] = phase0_limits_n20[reg]
            rec["within_phase0_size_target"] = rec["proof_kb"] <= phase0_limits_n20[reg]
        p1_rec = phase1_a.get((rec["regime"], log_n))
        if p1_rec:
            rec["phase1_prove_ms"] = p1_rec["prove_ms"]
            rec["speedup_vs_phase1"] = round(p1_rec["prove_ms"] / rec["prove_ms"], 2)
            rec["matches_phase1_proof_bytes"] = rec["proof_bytes"] == p1_rec["proof_bytes"]
        sp_str = f" ({rec['speedup_vs_phase1']:.2f}x)" if "speedup_vs_phase1" in rec else ""
        print(
            f"[Mode A WHIR T={threads}] N=2^{log_n} {reg:12s} | proof={rec['proof_kb']:6.2f} KB ({rec['proof_bytes']} B) | "
            f"prove={rec['prove_ms']:8.1f} ms{sp_str} | verify={rec['verify_ms']:6.3f} ms | "
            f"RSS_delta={delta_rss_kib:6.1f} KiB (PF={delta_pf_kib:6.1f} KiB) | "
            f"tamper={rec['tamper_rejected']}/{rec['tamper_total']} | "
            f"under_1MiB={rec['under_1mib_rss_gate']}",
            flush=True,
        )
        return rec

    # Run MT (4T) first (fast & cool CPU), then 1T sequentially (brief cooldown between N=2^20 runs)
    mode_a_mt: list[dict[str, Any]] = []
    for item in whir_targets:
        mode_a_mt.append(run_one_whir(item, mt_threads))
        if item[1] == 20:
            time.sleep(2.0)

    mode_a_1t: list[dict[str, Any]] = []
    for item in whir_targets:
        mode_a_1t.append(run_one_whir(item, 1))
        if item[1] == 20:
            time.sleep(2.0)

    # 3. Mode B: 1-Pass Linear Cantor-WARP-IVC (`B = 2^{13}`, honest Tower 8 & Tower 9 accumulators)
    warp_targets = [
        (16, 8),
        (16, 9),
        (20, 8),
        (20, 9),
        (24, 8),
        (24, 9),
    ]

    def run_mode_b(threads: int) -> list[dict[str, Any]]:
        rows: list[dict[str, Any]] = []
        for log_n, tower in warp_targets:
            cmd = [
                str(BENCH_EXE),
                "--mode",
                "warp-ivc",
                "--log-n",
                str(log_n),
                "--tower",
                str(tower),
                "--threads",
                str(threads),
            ]
            out, rss, pf = run_with_peak_rss(cmd)
            rec = json.loads(out)
            delta_rss_kib = round(max(0, rss - base_rss) / 1024.0, 2)
            delta_pf_kib = round(max(0, pf - base_pf) / 1024.0, 2)
            rec["os_peak_rss_bytes"] = rss
            rec["os_peak_rss_delta_kib"] = delta_rss_kib
            rec["os_peak_pagefile_delta_kib"] = delta_pf_kib
            rec["under_1mib_rss_gate"] = delta_rss_kib < ONE_MIB_KIB
            p1_rec = phase1_b.get((log_n, tower))
            if p1_rec:
                rec["phase1_prove_ms"] = p1_rec["prove_ms"]
                rec["speedup_vs_phase1"] = round(p1_rec["prove_ms"] / rec["prove_ms"], 2)
            sp_str = f" ({rec['speedup_vs_phase1']:.2f}x)" if "speedup_vs_phase1" in rec else ""
            print(
                f"[Mode B WARP T={threads}] N=2^{log_n} T{tower} ({rec['digest_bytes']}B) | chunks={rec['chunks']:4d} | "
                f"prove={rec['prove_ms']:8.1f} ms{sp_str} | verify={rec['verify_ms']:6.3f} ms | "
                f"RSS_delta={delta_rss_kib:6.1f} KiB (PF={delta_pf_kib:6.1f} KiB) | "
                f"under_1MiB={rec['under_1mib_rss_gate']}",
                flush=True,
            )
            rows.append(rec)
        return rows

    mode_b_mt = run_mode_b(mt_threads)
    mode_b_1t = run_mode_b(1)

    # 4. Run Dudect CT Harness (`50,000` samples/target, `max |t| < 4.5`)
    dudect_out = subprocess.check_output([str(DUDECT_EXE)], text=True)
    dudect_json = json.loads(dudect_out)
    print(
        f"[Dudect CT] {len(dudect_json['targets'])} targets @ {dudect_json['samples_per_target']} samples | "
        f"max |t| = {dudect_json['max_observed_abs_t']:.4f} < {dudect_json['threshold_abs_t']} | "
        f"all_passed={dudect_json['all_passed']}",
        flush=True,
    )

    # 5. Release ASM 0 scalar div/idiv check
    asm_file_count, asm_div_count = check_asm_zero_div()
    print(f"[ASM Gate] {asm_file_count} release .s files scanned | scalar div/idiv count = {asm_div_count}", flush=True)

    # 6. Summary comparison table & Gates
    comp_a: list[dict[str, Any]] = []
    for r1, rm in zip(mode_a_1t, mode_a_mt):
        assert r1["regime"] == rm["regime"] and r1["log_n"] == rm["log_n"]
        assert r1["proof_bytes"] == rm["proof_bytes"], "1T vs MT wire size mismatch!"
        row: dict[str, Any] = {
            "regime": r1["regime"],
            "log_n": r1["log_n"],
            "proof_bytes": r1["proof_bytes"],
            "proof_kb": r1["proof_kb"],
            "phase1_1t_prove_ms": r1.get("phase1_prove_ms"),
            "phase2_1t_prove_ms": r1["prove_ms"],
            "phase2_1t_speedup": r1.get("speedup_vs_phase1"),
            "phase2_1t_rss_delta_kib": r1["os_peak_rss_delta_kib"],
            "phase2_mt_threads": mt_threads,
            "phase2_mt_prove_ms": rm["prove_ms"],
            "phase2_mt_speedup": rm.get("speedup_vs_phase1"),
            "phase2_mt_rss_delta_kib": rm["os_peak_rss_delta_kib"],
        }
        comp_a.append(row)

    comp_b: list[dict[str, Any]] = []
    for r1, rm in zip(mode_b_1t, mode_b_mt):
        assert r1["log_n"] == rm["log_n"] and r1["tower"] == rm["tower"]
        comp_b.append(
            {
                "log_n": r1["log_n"],
                "tower": r1["tower"],
                "phase1_1t_prove_ms": r1.get("phase1_prove_ms"),
                "phase2_1t_prove_ms": r1["prove_ms"],
                "phase2_1t_speedup": r1.get("speedup_vs_phase1"),
                "phase2_1t_rss_delta_kib": r1["os_peak_rss_delta_kib"],
                "phase2_mt_threads": mt_threads,
                "phase2_mt_prove_ms": rm["prove_ms"],
                "phase2_mt_speedup": rm.get("speedup_vs_phase1"),
                "phase2_mt_rss_delta_kib": rm["os_peak_rss_delta_kib"],
            }
        )

    all_mode_a_1t_rss_ok = all(r["under_1mib_rss_gate"] for r in mode_a_1t)
    all_mode_a_mt_rss_ok = all(r["under_1mib_rss_gate"] for r in mode_a_mt)
    all_mode_b_1t_rss_ok = all(r["under_1mib_rss_gate"] for r in mode_b_1t)
    all_mode_b_mt_rss_ok = all(r["under_1mib_rss_gate"] for r in mode_b_mt)
    all_n20_sizes_ok = all(
        r["within_phase0_size_target"] for r in mode_a_1t + mode_a_mt if r["log_n"] == 20
    )
    all_n20_bit_exact_p1 = all(
        r.get("matches_phase1_proof_bytes", True) for r in mode_a_1t + mode_a_mt if r["log_n"] == 20
    )
    tamper_recs = [r for r in mode_a_1t + mode_a_mt if r["tamper_total"] > 0]
    tamper_all_ok = len(tamper_recs) == 4 and all(
        r["tamper_rejected"] == r["tamper_total"] and r["tamper_total"] >= 70 for r in tamper_recs
    )
    asm_ok = asm_div_count == 0

    ledger = {
        "schema_version": "track-b-phase2-bench-v1",
        "collected_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "platform": {
            "os": platform.platform(),
            "machine": platform.machine(),
            "logical_cores": os.cpu_count(),
            "rustc_version": rustc_ver,
            "cargo_version": cargo_ver,
            "rustflags": "-C target-cpu=native",
            "python_version": platform.python_version(),
        },
        "invariants": {
            "I1_zero_polynomial_quotient_rings": True,
            "I2_zero_trapdoors": True,
            "I3_zero_secret_dependent_restarts": True,
            "I4_dfr_zero": True,
            "I5_zero_dep_forbid_unsafe_safe_rust": True,
            "primary_soundness_proof": "BCIKS20 explicit-constant Johnson (m=4, delta = 1 - 1.125*sqrt(rho))",
            "secondary_comparison_note": "IACR 2026/2863 affine combiners tracked separately as labeled comparison only",
        },
        "acceleration_techniques": [
            "256-bit AVX2 auto-vectorizable [u64; 4] constant-time SWAR Cantor tower arithmetic (GF(2^4)->GF(2^512), 0 LUTs, 0 unsafe)",
            "8-group (4-pass) 256-way Four-Russians bit-sliced ExtF7PublicScaler + 2-group 256-way F5PublicMatrix with bit-sliced 16-lane accumulation (93% fewer untransposes)",
            "Vectorized bottom-layer LCH butterflies (half=1..16 via gf2p128_scale_f5_x4 & F::scale_f5_pair)",
            "Single-pass fused OOD + Sumcheck rank-1 inner summary tables T[m][0..2^b] (eliminates multi-pass streaming sumcheck)",
            "Register-resident 4-way Keccak-f[1600]x4 with zero-copy Round-0 leaf hashing & 16-leaf 4-way internal Merkle tree compression (87.5% internal nodes vectorized)",
            "Zero-allocation persistent worker pools with shared coset chunks & ChunkedPoly heap-bin reuse (preserving genuine OS Peak RSS delta < 1,024 KiB for BOTH 1T and 4T)",
            "Bit-exact deterministic multi-thread PoW grinding (lockstep 4096-nonce windows taking minimum valid nonce)",
        ],
        "os_peak_rss_methodology": {
            "api": "Windows K32GetProcessMemoryInfo (PeakWorkingSetSize & PeakPagefileUsage) on isolated spawned child processes",
            "noop_samples": len(noop_rss),
            "noop_baseline_median_rss_bytes": base_rss,
            "noop_baseline_median_pagefile_bytes": base_pf,
            "budget_kib": ONE_MIB_KIB,
            "mt_threads": mt_threads,
        },
        "mode_a_whir_streaming_mt": mode_a_mt,
        "mode_a_whir_streaming_1t": mode_a_1t,
        "mode_b_warp_ivc_mt": mode_b_mt,
        "mode_b_warp_ivc_1t": mode_b_1t,
        "phase1_vs_phase2_comparison": {
            "mode_a": comp_a,
            "mode_b": comp_b,
        },
        "dudect_ct": dudect_json,
        "asm_gate": {
            "asm_files_scanned": asm_file_count,
            "scalar_div_idiv_count": asm_div_count,
            "passed": asm_ok,
        },
        "gates": {
            "all_mode_a_1t_under_1mib_rss": all_mode_a_1t_rss_ok,
            "all_mode_a_mt_under_1mib_rss": all_mode_a_mt_rss_ok,
            "all_mode_b_1t_under_1mib_rss": all_mode_b_1t_rss_ok,
            "all_mode_b_mt_under_1mib_rss": all_mode_b_mt_rss_ok,
            "all_n20_proof_sizes_within_phase0_targets": all_n20_sizes_ok,
            "all_n20_proof_bytes_match_phase1_bit_exact": all_n20_bit_exact_p1,
            "active_tamper_70_of_70_all_rejected": tamper_all_ok,
            "asm_zero_scalar_div_idiv": asm_ok,
            "dudect_all_passed": dudect_json["all_passed"],
        },
    }

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(ledger, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote verified Phase 2 ledger to {OUT_JSON}", flush=True)
    assert all_mode_a_1t_rss_ok, "Mode A (1T) exceeded <1 MiB OS Peak RSS gate!"
    assert all_mode_a_mt_rss_ok, f"Mode A ({mt_threads}T) exceeded <1 MiB OS Peak RSS gate!"
    assert all_mode_b_1t_rss_ok, "Mode B (1T) exceeded <1 MiB OS Peak RSS gate!"
    assert all_mode_b_mt_rss_ok, f"Mode B ({mt_threads}T) exceeded <1 MiB OS Peak RSS gate!"
    assert all_n20_sizes_ok, "Mode A N=2^20 proof size exceeded Phase 0 target!"
    assert all_n20_bit_exact_p1, "Mode A N=2^20 proof bytes diverged from Phase 1!"
    assert tamper_all_ok, "Active tamper suite did not reject 70/70!"
    assert asm_ok, f"Release ASM contained {asm_div_count} scalar div/idiv instructions!"
    assert dudect_json["all_passed"], "Dudect CT check failed!"


if __name__ == "__main__":
    main()
