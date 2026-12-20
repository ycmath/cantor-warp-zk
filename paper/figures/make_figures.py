#!/usr/bin/env python3
"""
Generate publication-grade vector PDF figures for the Track B LNCS manuscript from verified
Phase 0, Phase 1, and Phase 2 JSON ledgers, embedding per-figure SHA-256 data digests in PDF metadata.

Usage:
  python -B paper/figures/make_figures.py                # render figures
  python -B paper/figures/make_figures.py --verify-only  # verify digests and detect swapped files
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

REPO_ROOT = Path(__file__).resolve().parents[2]
FIG_DIR = Path(__file__).resolve().parent
PHASE0_DIR = REPO_ROOT / "phase0"
RESULTS_DIR = REPO_ROOT / "results"

# Exact LNCS \textwidth = 122 mm = 4.80315 inches
LNCS_WIDTH_IN = 122.0 / 25.4


def load_ledgers() -> tuple[dict, dict, dict]:
    wb = json.loads((PHASE0_DIR / "warp_budget_results.json").read_text(encoding="utf-8"))
    p1 = json.loads((RESULTS_DIR / "trackb_phase1_bench.json").read_text(encoding="utf-8"))
    p2 = json.loads((RESULTS_DIR / "trackb_phase2_bench.json").read_text(encoding="utf-8"))
    return wb, p1, p2


def compute_digest(tag: str, payload: object) -> str:
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    h = hashlib.sha256(raw).hexdigest()[:16]
    # Hyphens only (no underscores) for safe PDF metadata matching
    return f"cantor-warp-zk-{tag}-{h}"


def configure_rc() -> None:
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 8.0,
            "axes.titlesize": 8.3,
            "axes.labelsize": 7.8,
            "xtick.labelsize": 7.2,
            "ytick.labelsize": 7.2,
            "legend.fontsize": 6.2,
            "axes.linewidth": 0.7,
            "lines.linewidth": 1.3,
            "lines.markersize": 4.2,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
        }
    )


def find_mode_a(rows: list[dict], log_n: int, regime: str) -> dict:
    for r in rows:
        if r["log_n"] == log_n and r["regime"] == regime:
            return r
    raise KeyError((log_n, regime))


def find_mode_b(rows: list[dict], log_n: int, tower: int) -> dict:
    for r in rows:
        if r["log_n"] == log_n and r["tower"] == tower:
            return r
    raise KeyError((log_n, tower))


def fig_pareto_payload(wb: dict, p2: dict) -> dict:
    imp = wb["impossibility_and_pareto_summary"]
    n20 = imp["N=2^20"]
    live = p2["mode_a_whir_streaming_mt"]
    bars = [
        {"label": "Cap 1T", "kb": n20["QROM-128-32B-w20_ideal_capacity_1tree_floor"]["total_kb"], "kind": "floor"},
        {"label": "J(m=4) 1T", "kb": n20["QROM-128-32B-w20_johnson_m4_1tree_floor"]["total_kb"], "kind": "floor"},
        {"label": "ROM-128 T8", "kb": find_mode_a(live, 20, "Rom128")["proof_kb"], "kind": "live"},
        {"label": "QROM-85 T8", "kb": find_mode_a(live, 20, "Qrom85")["proof_kb"], "kind": "live"},
        {"label": "Q128 32B T9", "kb": find_mode_a(live, 20, "Qrom128_32B")["proof_kb"], "kind": "live"},
        {"label": "Q128 48B T9", "kb": find_mode_a(live, 20, "Qrom128_48B")["proof_kb"], "kind": "live"},
    ]
    ns = [16, 20, 24]
    scale = {
        "ns": ns,
        "rom128_t8": [imp[f"N=2^{k}"]["ROM-128-w20_cantor_whir_standalone"]["total_kb"] for k in ns],
        "qrom85_t8": [imp[f"N=2^{k}"]["QROM-85-BAL-w20_cantor_whir_standalone"]["total_kb"] for k in ns],
        "qrom128_32b": [imp[f"N=2^{k}"]["QROM-128-32B-w20_cantor_whir_standalone"]["total_kb"] for k in ns],
        "qrom128_48b": [imp[f"N=2^{k}"]["QROM-128-48B-STRICT-w20_cantor_whir_standalone"]["total_kb"] for k in ns],
        "cap_1t": [imp[f"N=2^{k}"]["QROM-128-32B-w20_ideal_capacity_1tree_floor"]["total_kb"] for k in ns],
    }
    return {"bars_n20": bars, "scaling": scale}


def fig_rss_timing_payload(p1: dict, p2: dict) -> dict:
    ma_1t = p2["mode_a_whir_streaming_1t"]
    ma_4t = p2["mode_a_whir_streaming_mt"]
    mb_1t = p2["mode_b_warp_ivc_1t"]
    mb_4t = p2["mode_b_warp_ivc_mt"]
    rss_bars = [
        {"label": "A $2^{20}$ ROM", "kib_1t": find_mode_a(ma_1t, 20, "Rom128")["os_peak_rss_delta_kib"], "kib_4t": find_mode_a(ma_4t, 20, "Rom128")["os_peak_rss_delta_kib"], "mode": "A"},
        {"label": "A $2^{20}$ Q85", "kib_1t": find_mode_a(ma_1t, 20, "Qrom85")["os_peak_rss_delta_kib"], "kib_4t": find_mode_a(ma_4t, 20, "Qrom85")["os_peak_rss_delta_kib"], "mode": "A"},
        {"label": "A $2^{20}$ Q32", "kib_1t": find_mode_a(ma_1t, 20, "Qrom128_32B")["os_peak_rss_delta_kib"], "kib_4t": find_mode_a(ma_4t, 20, "Qrom128_32B")["os_peak_rss_delta_kib"], "mode": "A"},
        {"label": "A $2^{20}$ Q48", "kib_1t": find_mode_a(ma_1t, 20, "Qrom128_48B")["os_peak_rss_delta_kib"], "kib_4t": find_mode_a(ma_4t, 20, "Qrom128_48B")["os_peak_rss_delta_kib"], "mode": "A"},
        {"label": "B $2^{24}$ T8", "kib_1t": find_mode_b(mb_1t, 24, 8)["os_peak_rss_delta_kib"], "kib_4t": find_mode_b(mb_4t, 24, 8)["os_peak_rss_delta_kib"], "mode": "B"},
        {"label": "B $2^{24}$ T9", "kib_1t": find_mode_b(mb_1t, 24, 9)["os_peak_rss_delta_kib"], "kib_4t": find_mode_b(mb_4t, 24, 9)["os_peak_rss_delta_kib"], "mode": "B"},
    ]
    timing = {
        "ns_a": [16, 20],
        "p1_a_q48": [find_mode_a(p1["mode_a_whir_streaming"], k, "Qrom128_48B")["prove_ms"] / 1000.0 for k in (16, 20)],
        "p2_1t_a_q48": [find_mode_a(ma_1t, k, "Qrom128_48B")["prove_ms"] / 1000.0 for k in (16, 20)],
        "p2_4t_a_q48": [find_mode_a(ma_4t, k, "Qrom128_48B")["prove_ms"] / 1000.0 for k in (16, 20)],
        "p2_4t_a_rom": [find_mode_a(ma_4t, k, "Rom128")["prove_ms"] / 1000.0 for k in (16, 20)],
        "ns_b": [16, 20, 24],
        "p1_b_t9": [find_mode_b(p1["mode_b_warp_ivc"], k, 9)["prove_ms"] / 1000.0 for k in (16, 20, 24)],
        "p2_4t_b_t9": [find_mode_b(mb_4t, k, 9)["prove_ms"] / 1000.0 for k in (16, 20, 24)],
        "p2_4t_b_t8": [find_mode_b(mb_4t, k, 8)["prove_ms"] / 1000.0 for k in (16, 20, 24)],
    }
    return {"rss_bars": rss_bars, "timing": timing}


def render_pareto(payload: dict, digest: str, out_path: Path) -> None:
    configure_rc()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(LNCS_WIDTH_IN, 2.48), dpi=300)

    bars = payload["bars_n20"]
    xs = list(range(len(bars)))
    vals = [b["kb"] for b in bars]
    colors = ["#7f8c8d" if b["kind"] == "floor" else "#1b4f72" for b in bars]
    rects = ax1.bar(xs, vals, width=0.60, color=colors, edgecolor="black", linewidth=0.45)
    rects[0].set_label("1-tree lower floor")
    rects[2].set_label("Cantor-WHIR (live)")
    ax1.axhline(20.0, color="#b03a2e", linestyle=":", linewidth=1.1, label="20 KB ceiling")
    ax1.axhspan(250.0, 340.0, color="#f9e79f", alpha=0.38, label="Binius64 (250\u2013500 KiB)")
    ax1.set_xticks(xs)
    ax1.set_xticklabels([b["label"] for b in bars], rotation=30, ha="right", fontsize=6.2)
    ax1.set_ylabel("Proof size (KB)")
    ax1.set_ylim(0, 340)
    ax1.set_title("(a) $N{=}2^{20}$ Pareto ($\\rho_0{=}1/32$)")
    ax1.grid(True, axis="y", linestyle=":", linewidth=0.5, alpha=0.65)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=5.8)

    sc = payload["scaling"]
    ns = sc["ns"]
    ax2.plot(ns, sc["qrom128_48b"], marker="s", linestyle="-", color="#b03a2e", label="QROM-128 (48 B, T9)")
    ax2.plot(ns, sc["qrom128_32b"], marker="o", linestyle="--", color="#cb4335", label="QROM-128 (32 B, T9)")
    ax2.plot(ns, sc["qrom85_t8"], marker="^", linestyle="-.", color="#7d3c98", label="QROM-85 (32 B, T8)")
    ax2.plot(ns, sc["rom128_t8"], marker="d", linestyle="-", color="#1b4f72", label="ROM-128 (32 B, T8)")
    ax2.plot(ns, sc["cap_1t"], marker="x", linestyle=":", color="#616a6b", label="Cap 1T floor (QROM)")
    ax2.set_xticks(ns)
    ax2.set_xticklabels([f"$2^{{{k}}}$" for k in ns])
    ax2.set_xlabel("Witness size $N$")
    ax2.set_ylabel("Proof size (KB)")
    ax2.set_ylim(0, 440)
    ax2.set_title("(b) Analytical scaling ($m{=}4$)")
    ax2.grid(True, linestyle=":", linewidth=0.5, alpha=0.65)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=5.8)

    fig.tight_layout(pad=0.55, w_pad=0.95)
    fig.savefig(
        out_path,
        format="pdf",
        metadata={"Title": digest, "Subject": digest, "Creator": "matplotlib"},
    )
    plt.close(fig)


def render_rss_timing(payload: dict, digest: str, out_path: Path) -> None:
    configure_rc()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(LNCS_WIDTH_IN, 2.55), dpi=300)

    # Panel (a): Paired 1T vs 4T OS peak RSS delta against 1,024 KiB ceiling
    rb = payload["rss_bars"]
    xs = list(range(len(rb)))
    w = 0.36
    x_1t = [x - w / 2 for x in xs]
    x_4t = [x + w / 2 for x in xs]
    ax1.bar(x_1t, [r["kib_1t"] for r in rb], width=w, color="#5499c7", edgecolor="black", linewidth=0.4, label="Phase 2 (1T)")
    ax1.bar(x_4t, [r["kib_4t"] for r in rb], width=w, color="#1b4f72", edgecolor="black", linewidth=0.4, label="Phase 2 (4T)")
    ax1.axhline(1024.0, color="#b03a2e", linestyle="--", linewidth=1.2, label="1 MiB gate")
    ax1.set_xticks(xs)
    ax1.set_xticklabels([r["label"] for r in rb], rotation=30, ha="right", fontsize=6.1)
    ax1.set_ylabel("OS peak RSS delta (KiB)")
    ax1.set_ylim(0, 1260)
    ax1.set_title("(a) Phase 2 OS peak RSS (1T/4T)")
    ax1.grid(True, axis="y", linestyle=":", linewidth=0.5, alpha=0.65)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=5.6)

    # Panel (b): Phase 1 -> Phase 2 runtime speedup curves (log y)
    tm = payload["timing"]
    ax2.plot(tm["ns_a"], tm["p1_a_q48"], marker="^", linestyle=":", color="#7f8c8d", label="Mode A P1 (Q48)")
    ax2.plot(tm["ns_a"], tm["p2_1t_a_q48"], marker="s", linestyle="-.", color="#d35400", label="Mode A P2 1T (Q48)")
    ax2.plot(tm["ns_a"], tm["p2_4t_a_q48"], marker="s", linestyle="-", color="#b03a2e", label="Mode A P2 4T (Q48)")
    ax2.plot(tm["ns_a"], tm["p2_4t_a_rom"], marker="o", linestyle="--", color="#1b4f72", label="Mode A P2 4T (ROM)")
    ax2.plot(tm["ns_b"], tm["p1_b_t9"], marker="x", linestyle=":", color="#9b59b6", label="Mode B P1 (T9)")
    ax2.plot(tm["ns_b"], tm["p2_4t_b_t9"], marker="d", linestyle="-.", color="#6c3483", label="Mode B P2 4T (T9)")
    ax2.plot(tm["ns_b"], tm["p2_4t_b_t8"], marker="v", linestyle="-", color="#1e8449", label="Mode B P2 4T (T8)")
    ax2.set_yscale("log")
    ax2.set_ylim(0.12, 1600)
    ax2.set_xticks([16, 20, 24])
    ax2.set_xticklabels(["$2^{16}$", "$2^{20}$", "$2^{24}$"])
    ax2.set_xlabel("Witness size $N$")
    ax2.set_ylabel("Prover time (s)")
    ax2.set_title("(b) Phase 1 to Phase 2 speedup")
    ax2.grid(True, which="both", linestyle=":", linewidth=0.5, alpha=0.65)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=5.1, ncol=1)

    fig.tight_layout(pad=0.55, w_pad=0.95)
    fig.savefig(
        out_path,
        format="pdf",
        metadata={"Title": digest, "Subject": digest, "Creator": "matplotlib"},
    )
    plt.close(fig)


def verify_pdf_digest(pdf_path: Path, expected_digest: str) -> bool:
    if not pdf_path.exists():
        print(f"MISSING FIGURE: {pdf_path}", file=sys.stderr)
        return False
    raw = pdf_path.read_bytes()
    ascii_hit = expected_digest.encode("ascii") in raw
    utf16_hit = expected_digest.encode("utf-16-be") in raw
    if not (ascii_hit or utf16_hit):
        print(f"DIGEST MISMATCH in {pdf_path.name}: expected {expected_digest}", file=sys.stderr)
        return False
    return True


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()

    wb, p1, p2 = load_ledgers()
    p_pareto = fig_pareto_payload(wb, p2)
    p_rss = fig_rss_timing_payload(p1, p2)

    d_pareto = compute_digest("fig-pareto-sizes", p_pareto)
    d_rss = compute_digest("fig-rss-and-timing", p_rss)

    f_pareto = FIG_DIR / "fig_pareto_sizes.pdf"
    f_rss = FIG_DIR / "fig_rss_and_timing.pdf"

    if args.verify_only:
        ok1 = verify_pdf_digest(f_pareto, d_pareto)
        ok2 = verify_pdf_digest(f_rss, d_rss)
        if not (ok1 and ok2):
            return 1
        print(f"PASS figures --verify-only: {d_pareto}, {d_rss}")
        return 0

    render_pareto(p_pareto, d_pareto, f_pareto)
    render_rss_timing(p_rss, d_rss, f_rss)
    assert verify_pdf_digest(f_pareto, d_pareto)
    assert verify_pdf_digest(f_rss, d_rss)
    print(f"RENDERED figures cleanly: {d_pareto}, {d_rss}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
