#!/usr/bin/env python3
"""
Positional Number, Table-Cell, Inequality, and Ledger Parity Gate for the Track B LNCS Manuscript.

Verifies:
1. Every table cell is bound positionally to (table_label, header_tuple, row_index, col_index).
2. Every section's ordered numeric literals and critical inequalities match `number_manifest.json`
   positionally (catching swaps, omissions, unit edits, and inequality flips).
3. ALL rows of ALL quantitative tables and key prose metrics cross-check directly against the live
   JSON ledgers in `phase0/`, `lean4/track_b_lean_audit.json`, `results/trackb_phase1_bench.json`,
   and `results/trackb_phase2_bench.json`.
4. `--self-test` executes an in-memory mutation suite (cell swap, row swap, header swap,
   unit change, inequality flip, figure swap, parameter edit) confirming every mutation FAILS
   without writing any mutated file to disk.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

PAPER_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent
SECTIONS_DIR = PAPER_DIR / "sections"
MANIFEST_PATH = PAPER_DIR / "number_manifest.json"

NUM_RE = re.compile(r"\b\d+(?:,\d{3})*(?:\.\d+)?\b")
INEQ_RE = re.compile(
    r"(?:\\le|\\ge|<|>|\\iff|=)\s*(?:2\^\{-?\d+(?:\.\d+)?\}|\d+(?:,\d{3})*(?:\.\d+)?)"
)


def strip_tex_comments(src: str) -> str:
    return "\n".join(re.sub(r"(?<!\\)%.*$", "", line) for line in src.splitlines())


def parse_tables(tex: str) -> list[dict]:
    tables: list[dict] = []
    for m in re.finditer(r"\\begin\{table\}.*?\\end\{table\}", tex, flags=re.S):
        blk = m.group(0)
        lbl_m = re.search(r"\\label\{([^}]+)\}", blk)
        label = lbl_m.group(1) if lbl_m else f"unnamed_{len(tables)}"
        tab_m = re.search(r"\\begin\{tabular\}\{[^}]*\}(.*?)\\end\{tabular\}", blk, flags=re.S)
        if not tab_m:
            continue
        body = tab_m.group(1)
        raw_rows = [r.strip() for r in body.split(r"\\") if r.strip()]
        headers: list[str] = []
        rows: list[list[str]] = []
        for rr in raw_rows:
            clean = re.sub(r"\\(?:toprule|midrule|bottomrule)\b", "", rr).strip()
            if not clean or "&" not in clean:
                continue
            cells = [re.sub(r"\s+", " ", c.strip()) for c in clean.split("&")]
            if not headers:
                headers = cells
            else:
                rows.append(cells)
        tables.append({"label": label, "headers": headers, "rows": rows})
    return tables


def extract_manifest_from_texts(sec_texts: dict[str, str], fig_hashes: dict[str, str]) -> dict:
    sections_out: dict[str, dict] = {}
    all_tables: dict[str, dict] = {}
    for name in sorted(sec_texts):
        clean = strip_tex_comments(sec_texts[name])
        clean_nums = clean.replace("{,}", ",")
        sections_out[name] = {
            "ordered_numbers": NUM_RE.findall(clean_nums),
            "critical_relations": INEQ_RE.findall(clean_nums),
        }
        for tb in parse_tables(clean):
            all_tables[tb["label"]] = {
                "headers": tb["headers"],
                "rows": tb["rows"],
            }
    return {
        "schema_version": "cantor-warp-zk-positional-manifest-v2.0",
        "sections": sections_out,
        "tables": all_tables,
        "figure_sha256": fig_hashes,
    }


def load_disk_inputs() -> tuple[dict[str, str], dict[str, str]]:
    sec_texts = {p.name: p.read_text(encoding="utf-8") for p in sorted(SECTIONS_DIR.glob("*.tex"))}
    fig_hashes: dict[str, str] = {}
    for fp in sorted((PAPER_DIR / "figures").glob("*.pdf")):
        fig_hashes[fp.name] = hashlib.sha256(fp.read_bytes()).hexdigest()
    return sec_texts, fig_hashes


def verify_ledger_cross_checks(manifest: dict) -> list[str]:
    errors: list[str] = []
    dk = json.loads((REPO_ROOT / "phase0" / "redteam_dkttz_results.json").read_text(encoding="utf-8"))
    wb = json.loads((REPO_ROOT / "phase0" / "warp_budget_results.json").read_text(encoding="utf-8"))
    lean = json.loads((REPO_ROOT / "lean4" / "track_b_lean_audit.json").read_text(encoding="utf-8"))
    p1 = json.loads((REPO_ROOT / "results" / "trackb_phase1_bench.json").read_text(encoding="utf-8"))
    p2 = json.loads((REPO_ROOT / "results" / "trackb_phase2_bench.json").read_text(encoding="utf-8"))

    # 1. Lean 4 table: total decls + hygiene
    lean_rows = manifest["tables"]["tab:lean_modules"]["rows"]
    if str(lean["audited_declarations_count"]) not in lean_rows[-1][1]:
        errors.append(f"Lean total decls mismatch: {lean_rows[-1][1]} vs {lean['audited_declarations_count']}")
    if lean["warnings_count"] != 0 or not lean["all_axioms_standard"] or lean["hygiene_hits"]:
        errors.append("Lean audit ledger indicates warnings, hygiene hits, or non-standard axioms")

    # 2. Table 2 (tab:dkttz_field_sweep): all 5 N=2^20 rows vs redteam_dkttz_results.json
    sweep_n20 = {
        e["inv_rho"]: e
        for e in dk["exp4_candidates_and_parameter_sweep"]["parameter_sweep"]
        if e["log2_N"] == 20
    }
    dk_rows = manifest["tables"]["tab:dkttz_field_sweep"]["rows"]
    for idx, inv_rho in enumerate([2, 4, 8, 16, 32]):
        led = sweep_n20[inv_rho]
        row = dk_rows[idx]
        if row[1] != f"{led['delta_johnson_m4']:.4f}":
            errors.append(f"tab:dkttz_field_sweep rho=1/{inv_rho} delta mismatch: {row[1]} vs {led['delta_johnson_m4']:.4f}")
        if f"{led['bciks20_johnson_bits_F2_128']:.1f}" not in row[2]:
            errors.append(f"tab:dkttz_field_sweep T7 mismatch: {row[2]}")
        if f"{led['bciks20_johnson_bits_F2_256']:.1f}" not in row[3]:
            errors.append(f"tab:dkttz_field_sweep T8 mismatch: {row[3]}")
        if f"{led['bciks20_johnson_bits_F2_512']:.1f}" not in row[4]:
            errors.append(f"tab:dkttz_field_sweep T9 mismatch: {row[4]}")
        if row[6] != f"{led['queries_johnson_ROM128_noPoW']} / {led['queries_johnson_ROM128_20bPoW']}":
            errors.append(f"tab:dkttz_field_sweep ROM queries mismatch: {row[6]}")
        if row[7] != f"{led['queries_johnson_QROM256rbr_noPoW']} / {led['queries_johnson_QROM256rbr_20bPoW']}":
            errors.append(f"tab:dkttz_field_sweep QROM queries mismatch: {row[7]}")

    # 3. Table 3 (tab:pareto_sizes): all 3 scaling rows vs warp_budget_results.json
    imp = wb["impossibility_and_pareto_summary"]
    p_rows = manifest["tables"]["tab:pareto_sizes"]["rows"]
    data_p_rows = [r for r in p_rows if r[0].startswith("$2^{")]
    for idx, k in enumerate([16, 20, 24]):
        nk = imp[f"N=2^{k}"]
        r = data_p_rows[idx]
        if r[1] != f"{nk['QROM-128-32B-w20_ideal_capacity_1tree_floor']['total_kb']:.2f}":
            errors.append(f"tab:pareto_sizes N=2^{k} Cap 1T mismatch: {r[1]}")
        if r[2] != f"{nk['ROM-128-F128-w20_cantor_whir_standalone']['total_kb']:.2f}":
            errors.append(f"tab:pareto_sizes N=2^{k} ROM-F128 mismatch: {r[2]}")
        exp_rom = f"{nk['ROM-128-w20_1tree_johnson_m4']['total_kb']:.2f} / {nk['ROM-128-w20_cantor_whir_standalone']['total_kb']:.2f}"
        if r[3] != exp_rom:
            errors.append(f"tab:pareto_sizes N=2^{k} ROM-T8 mismatch: {r[3]} vs {exp_rom}")
        if r[4] != f"{nk['QROM-85-BAL-w20_cantor_whir_standalone']['total_kb']:.2f}":
            errors.append(f"tab:pareto_sizes N=2^{k} QROM-85 mismatch: {r[4]}")
        exp_q32 = f"{nk['QROM-128-32B-w20_johnson_m4_1tree_floor']['total_kb']:.2f} / {nk['QROM-128-32B-w20_cantor_whir_standalone']['total_kb']:.2f}"
        if r[5] != exp_q32:
            errors.append(f"tab:pareto_sizes N=2^{k} QROM-128-32B mismatch: {r[5]} vs {exp_q32}")
        exp_q48 = f"{nk['QROM-128-48B-STRICT-w20_johnson_m4_1tree_floor']['total_kb']:.2f} / {nk['QROM-128-48B-STRICT-w20_cantor_whir_standalone']['total_kb']:.2f}"
        if r[6] != exp_q48:
            errors.append(f"tab:pareto_sizes N=2^{k} QROM-128-48B mismatch: {r[6]} vs {exp_q48}")

    # 4. Table 5 (tab:mode_a_eval): ALL 8 rows vs BOTH trackb_phase1_bench.json AND trackb_phase2_bench.json
    ma_rows = manifest["tables"]["tab:mode_a_eval"]["rows"]
    ma_p1 = p1["mode_a_whir_streaming"]
    ma_1t = p2["mode_a_whir_streaming_1t"]
    ma_4t = p2["mode_a_whir_streaming_mt"]
    if len(ma_rows) != len(ma_4t):
        errors.append(f"tab:mode_a_eval row count mismatch: {len(ma_rows)} vs {len(ma_4t)}")
    else:
        for r, l1, l2_1t, l2_4t in zip(ma_rows, ma_p1, ma_1t, ma_4t):
            tag = f"({l2_4t['log_n']}, {l2_4t['regime']})"
            if r[2] != f"{l2_4t['proof_kb']:.2f}":
                errors.append(f"Mode A KB mismatch {tag}: {r[2]} vs {l2_4t['proof_kb']:.2f}")
            if r[3] != f"{l1['prove_ms'] / 1000.0:.2f}":
                errors.append(f"Mode A P1 prove_s mismatch {tag}: {r[3]} vs {l1['prove_ms'] / 1000.0:.2f}")
            if r[4] != f"{l2_1t['prove_ms'] / 1000.0:.2f}":
                errors.append(f"Mode A P2 1T prove_s mismatch {tag}: {r[4]} vs {l2_1t['prove_ms'] / 1000.0:.2f}")
            if r[5] != f"{l2_4t['prove_ms'] / 1000.0:.2f}":
                errors.append(f"Mode A P2 4T prove_s mismatch {tag}: {r[5]} vs {l2_4t['prove_ms'] / 1000.0:.2f}")
            if r[6] != f"{l2_4t['speedup_vs_phase1']:.2f}$\\times$":
                errors.append(f"Mode A speedup mismatch {tag}: {r[6]} vs {l2_4t['speedup_vs_phase1']:.2f}$\\times$")
            if r[7] != f"{l2_4t['verify_ms']:.2f}":
                errors.append(f"Mode A verify_ms mismatch {tag}: {r[7]} vs {l2_4t['verify_ms']:.2f}")
            exp_rss = f"{l2_1t['os_peak_rss_delta_kib']:,.1f} / {l2_4t['os_peak_rss_delta_kib']:,.1f}"
            if r[8] != exp_rss:
                errors.append(f"Mode A RSS 1T/4T mismatch {tag}: {r[8]} vs {exp_rss}")

    # 5. Table 6 (tab:mode_b_eval): ALL 6 rows vs BOTH trackb_phase1_bench.json AND trackb_phase2_bench.json
    mb_rows = manifest["tables"]["tab:mode_b_eval"]["rows"]
    mb_p1 = p1["mode_b_warp_ivc"]
    mb_1t = p2["mode_b_warp_ivc_1t"]
    mb_4t = p2["mode_b_warp_ivc_mt"]
    if len(mb_rows) != len(mb_4t):
        errors.append(f"tab:mode_b_eval row count mismatch: {len(mb_rows)} vs {len(mb_4t)}")
    else:
        for r, l1, l2_1t, l2_4t in zip(mb_rows, mb_p1, mb_1t, mb_4t):
            tag = f"(N=2^{l2_4t['log_n']}, T{l2_4t['tower']})"
            if r[2] != str(l2_4t["receipt_bytes"]):
                errors.append(f"Mode B receipt mismatch {tag}: {r[2]} vs {l2_4t['receipt_bytes']}")
            if r[3] != f"{l1['prove_ms'] / 1000.0:.2f}":
                errors.append(f"Mode B P1 prove_s mismatch {tag}: {r[3]} vs {l1['prove_ms'] / 1000.0:.2f}")
            if r[4] != f"{l2_1t['prove_ms'] / 1000.0:.2f}":
                errors.append(f"Mode B P2 1T prove_s mismatch {tag}: {r[4]} vs {l2_1t['prove_ms'] / 1000.0:.2f}")
            if r[5] != f"{l2_4t['prove_ms'] / 1000.0:.2f}":
                errors.append(f"Mode B P2 4T prove_s mismatch {tag}: {r[5]} vs {l2_4t['prove_ms'] / 1000.0:.2f}")
            if r[6] != f"{l2_4t['speedup_vs_phase1']:.2f}$\\times$":
                errors.append(f"Mode B speedup mismatch {tag}: {r[6]} vs {l2_4t['speedup_vs_phase1']:.2f}$\\times$")
            if r[7] != f"{l2_4t['verify_ms']:.2f}":
                errors.append(f"Mode B verify_ms mismatch {tag}: {r[7]} vs {l2_4t['verify_ms']:.2f}")
            exp_rss = f"{l2_1t['os_peak_rss_delta_kib']:,.1f} / {l2_4t['os_peak_rss_delta_kib']:,.1f}"
            if r[8] != exp_rss:
                errors.append(f"Mode B RSS 1T/4T mismatch {tag}: {r[8]} vs {exp_rss}")

    # 6. Phase 2 gates, Dudect max |t|, and DKTTZ concrete counterexamples cross-check
    if not all(p2["gates"].values()):
        errors.append(f"Phase 2 ledger has failed gate(s): {p2['gates']}")
    if p2["asm_gate"]["scalar_div_idiv_count"] != 0 or not p2["asm_gate"]["passed"]:
        errors.append("Phase 2 ASM gate failed in ledger")
    eval_nums = manifest["sections"]["07_evaluation.tex"]["ordered_numbers"]
    if f"{p2['dudect_ct']['max_observed_abs_t']:.4f}" not in eval_nums:
        errors.append("Phase 2 Dudect max |t| missing from 07_evaluation.tex")
    dk_nums = manifest["sections"]["03_dkttz_obstructions.tex"]["ordered_numbers"]
    c1a = dk["exp1_subspace_pullback_counterexamples"]["case_1a_F256_in_F65536_M16"]
    c1b = dk["exp1_subspace_pullback_counterexamples"]["case_1b_F256_in_F65536_M32"]
    for val in [
        f"{c1a['exact_distinct_bad_challenges']:,}",
        f"{c1a['violation_factor_over_N_over_q']:.2f}",
        f"{c1b['distinct_bad_challenges_witnessed']:,}",
        f"{c1b['violation_factor_lower_bound']:.2f}",
    ]:
        if val not in dk_nums:
            errors.append(f"DKTTZ counterexample number {val} missing from 03_dkttz_obstructions.tex")

    return errors


def compare_manifests(expected: dict, actual: dict) -> list[str]:
    errs: list[str] = []
    if set(expected["sections"]) != set(actual["sections"]):
        errs.append("Section set mismatch")
    else:
        for sec, edata in expected["sections"].items():
            adata = actual["sections"][sec]
            if edata["ordered_numbers"] != adata["ordered_numbers"]:
                errs.append(f"Positional number mismatch in {sec}")
            if edata["critical_relations"] != adata["critical_relations"]:
                errs.append(f"Critical relation/inequality mismatch in {sec}")
    if set(expected["tables"]) != set(actual["tables"]):
        errs.append("Table label set mismatch")
    else:
        for lbl, etb in expected["tables"].items():
            atb = actual["tables"][lbl]
            if etb["headers"] != atb["headers"]:
                errs.append(f"Table header mismatch in {lbl}")
            if etb["rows"] != atb["rows"]:
                errs.append(f"Table cell/row mismatch in {lbl}")
    if expected["figure_sha256"] != actual["figure_sha256"]:
        errs.append("Figure SHA-256 digest mismatch (possible figure swap or stale render)")
    return errs


def run_in_memory_mutation_suite(expected: dict, sec_texts: dict[str, str], fig_hashes: dict[str, str]) -> int:
    mutations: list[tuple[str, dict[str, str], dict[str, str]]] = []

    # M1: Cell swap inside tab:mode_a_eval
    m1 = dict(sec_texts)
    m1["07_evaluation.tex"] = m1["07_evaluation.tex"].replace(
        "92.73  & 434.31 & 71.05", "434.31  & 92.73 & 71.05", 1
    )
    mutations.append(("cell_swap", m1, fig_hashes))

    # M2: Row swap inside tab:mode_b_eval
    m2 = dict(sec_texts)
    r_a = "$2^{24}$ & T8 (32\\,B) & 216 & 18.83 & 3.45 & 1.60 & 11.75$\\times$ & 279.21 & 496.0 / 548.0 \\\\"
    r_b = "$2^{24}$ & T9 (48\\,B) & 360 & 27.63 & 4.35 & 2.36 & 11.71$\\times$ & 400.83 & 772.0 / 800.0 \\\\"
    assert r_a in m2["07_evaluation.tex"] and r_b in m2["07_evaluation.tex"]
    m2["07_evaluation.tex"] = m2["07_evaluation.tex"].replace(r_a + "\n" + r_b, r_b + "\n" + r_a, 1)
    mutations.append(("row_swap", m2, fig_hashes))

    # M3: Header swap inside tab:mode_a_eval
    m3 = dict(sec_texts)
    m3["07_evaluation.tex"] = m3["07_evaluation.tex"].replace(
        "1T (s) & 4T (s)", "4T (s) & 1T (s)", 1
    )
    mutations.append(("header_swap", m3, fig_hashes))

    # M4: Unit change inside tab:mode_a_eval header
    m4 = dict(sec_texts)
    m4["07_evaluation.tex"] = m4["07_evaluation.tex"].replace("Ver (ms)", "Ver (s)", 1)
    mutations.append(("unit_change", m4, fig_hashes))

    # M5: Inequality flip in 03_dkttz_obstructions.tex
    m5 = dict(sec_texts)
    m5["03_dkttz_obstructions.tex"] = m5["03_dkttz_obstructions.tex"].replace(
        r"\varepsilon_{\mathrm{BCIKS}} \le 2^{-440}", r"\varepsilon_{\mathrm{BCIKS}} \ge 2^{-440}", 1
    )
    mutations.append(("inequality_flip", m5, fig_hashes))

    # M6: Figure files swapped under their names
    fkeys = sorted(fig_hashes.keys())
    m6_figs = {fkeys[0]: fig_hashes[fkeys[1]], fkeys[1]: fig_hashes[fkeys[0]]}
    mutations.append(("figure_swap", sec_texts, m6_figs))

    # M7: Parameter digit edit in 03_dkttz_obstructions.tex
    m7 = dict(sec_texts)
    m7["03_dkttz_obstructions.tex"] = m7["03_dkttz_obstructions.tex"].replace("16.50", "16.51", 1)
    mutations.append(("parameter_change", m7, fig_hashes))

    for name, mod_sec, mod_fig in mutations:
        actual = extract_manifest_from_texts(mod_sec, mod_fig)
        errs = compare_manifests(expected, actual)
        if not errs:
            print(f"MUTATION SUITE FAIL: {name} was NOT caught!", file=sys.stderr)
            return 1
    print(f"PASS mutation suite: {len(mutations)}/{len(mutations)} in-memory mutations caught")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-manifest", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()

    sec_texts, fig_hashes = load_disk_inputs()
    actual = extract_manifest_from_texts(sec_texts, fig_hashes)

    ledger_errs = verify_ledger_cross_checks(actual)
    if ledger_errs:
        for e in ledger_errs:
            print(f"LEDGER CHECK FAIL: {e}", file=sys.stderr)
        return 1

    if args.write_manifest:
        MANIFEST_PATH.write_text(json.dumps(actual, indent=2) + "\n", encoding="utf-8", newline="\n")
        print(f"WROTE {MANIFEST_PATH} ({len(actual['sections'])} sections, {len(actual['tables'])} tables)")
        return 0

    if not MANIFEST_PATH.exists():
        print(f"MISSING manifest {MANIFEST_PATH} (run --write-manifest first)", file=sys.stderr)
        return 1

    expected = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    errs = compare_manifests(expected, actual)
    if errs:
        for e in errs:
            print(f"MANIFEST FAIL: {e}", file=sys.stderr)
        return 1

    if args.self_test:
        return run_in_memory_mutation_suite(expected, sec_texts, fig_hashes)

    print(
        f"PASS verify_paper_numbers: {len(actual['sections'])} sections | "
        f"{len(actual['tables'])} tables | {len(actual['figure_sha256'])} figures | ledger cross-checks OK"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
