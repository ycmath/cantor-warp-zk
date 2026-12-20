#!/usr/bin/env python3
"""
Standalone Mathlib-free Lean 4.36.0 Track B Phase 0 Gate Verification & Axiom Audit Harness.

Enforces:
1. Toolchain pinned to Lean 4.36.0, 0 Mathlib / external packages.
2. `lake build` exits 0 with 0 errors and 0 warnings.
3. Nested-comment-aware lexical hygiene scan across all `.lean` files:
   0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `opaque`,
   0 `@[extern]`, 0 `@[implemented_by]`, 0 `unsafe`, 0 Mathlib imports.
4. Live `#print axioms` via `lake env lean --stdin` across all audited declarations,
   verifying ONLY `{propext, Classical.choice, Quot.sound}` or empty.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

GATE_DIR = Path(__file__).resolve().parent
OUTPUT_JSON = GATE_DIR / "track_b_lean_audit.json"

FORBIDDEN_TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bopaque\b",
    r"@\[extern\b",
    r"@\[implemented_by\b",
    r"\bunsafe\b",
    r"\bimport\s+Mathlib\b",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

AUDITED_DECLS = [
    # TrackBGate.CantorTower
    "TrackBGate.CantorTower.instIsCharTwoFieldBool",
    "TrackBGate.CantorTower.cantor_as_no_root",
    "TrackBGate.CantorTower.tower_field_aux",
    "TrackBGate.CantorTower.instIsCharTwoFieldTower",
    "TrackBGate.CantorTower.tEmbed_mul",
    "TrackBGate.CantorTower.wGen_sq_add_wGen",
    # TrackBGate.DkttzAndJohnson
    "TrackBGate.DkttzAndJohnson.agreeCount_add_hammingDist",
    "TrackBGate.DkttzAndJohnson.hammingDist_symm",
    "TrackBGate.DkttzAndJohnson.hammingDist_triangle",
    "TrackBGate.DkttzAndJohnson.two_mul_le_sq_add_sq",
    "TrackBGate.DkttzAndJohnson.nat_cauchy_schwarz",
    "TrackBGate.DkttzAndJohnson.agree_double_count",
    "TrackBGate.DkttzAndJohnson.agree_sq_upper_bound",
    "TrackBGate.DkttzAndJohnson.pairwise_agree_sum_bound",
    "TrackBGate.DkttzAndJohnson.johnson_bound_exact_nat",
    "TrackBGate.DkttzAndJohnson.johnson_list_size_bound",
    "TrackBGate.DkttzAndJohnson.char2_coset_collapse_obstruction",
    "TrackBGate.DkttzAndJohnson.subspaceVanishGF4_add",
    "TrackBGate.DkttzAndJohnson.subspaceVanishGF4_zero_on_GF4",
    "TrackBGate.DkttzAndJohnson.subspaceVanishGF4_image_in_GF4",
    "TrackBGate.DkttzAndJohnson.dkttz_gf16_four_coset_collisions",
    "TrackBGate.DkttzAndJohnson.gf16_johnson_strict_list_cap",
    # TrackBGate.WarpAndQromBcs
    "TrackBGate.WarpAndQromBcs.NNRat.le_trans",
    "TrackBGate.WarpAndQromBcs.NNRat.add_le_add",
    "TrackBGate.WarpAndQromBcs.NNRat.mul_le_mul",
    "TrackBGate.WarpAndQromBcs.NNRat.pow_le_pow",
    "TrackBGate.WarpAndQromBcs.NNRat.oneSub_antitone",
    "TrackBGate.WarpAndQromBcs.ratSum_le",
    "TrackBGate.WarpAndQromBcs.ratSum_const_le",
    "TrackBGate.WarpAndQromBcs.warp_r_round_folding_soundness",
    "TrackBGate.WarpAndQromBcs.warp_total_iop_soundness",
    "TrackBGate.WarpAndQromBcs.warp_uniform_iop_soundness",
    "TrackBGate.WarpAndQromBcs.qrom_bcs_total_knowledge_error",
    "TrackBGate.WarpAndQromBcs.qrom_merkle_128bit_digest_bht_fails",
    "TrackBGate.WarpAndQromBcs.qrom_merkle_192bit_collapses_at_2pow64_while_256bit_survives",
    "TrackBGate.WarpAndQromBcs.qrom_pow_grover_half_effect",
    "TrackBGate.WarpAndQromBcs.binary_field_mult_group_order_odd",
    # TrackBGate.BciksExplicitCert
    "TrackBGate.BciksExplicitCert.nine_pow_13_lt_two_pow_42",
    "TrackBGate.BciksExplicitCert.two_pow_41_lt_nine_pow_13",
    "TrackBGate.BciksExplicitCert.bciks_m4_cert_of_exponent_le",
    "TrackBGate.BciksExplicitCert.bciks_m4_fails_of_exponent_ge",
    "TrackBGate.BciksExplicitCert.tower7_bciks_fails_rom128",
    "TrackBGate.BciksExplicitCert.tower8_bciks_cert_184b_N20",
    "TrackBGate.BciksExplicitCert.tower8_bciks_cert_176b_N24",
    "TrackBGate.BciksExplicitCert.tower8_bciks_fails_qrom128",
    "TrackBGate.BciksExplicitCert.tower9_bciks_cert_440b_N20",
    "TrackBGate.BciksExplicitCert.tower9_bciks_cert_432b_N24",
    "TrackBGate.BciksExplicitCert.qrom_folding_error_bound",
    "TrackBGate.BciksExplicitCert.tower9_qrom128_folding_error_negligible",
    "TrackBGate.BciksExplicitCert.johnson_m4_rho32_one_sub_lt_199_1000",
    "TrackBGate.BciksExplicitCert.johnson_m4_rho32_one_sub_lt_one_fifth",
    "TrackBGate.BciksExplicitCert.rom128_w0_q55_query_cert",
    "TrackBGate.BciksExplicitCert.rom128_w20_q47_query_cert",
    "TrackBGate.BciksExplicitCert.qrom128_r0_q105_query_cert",
    # TrackBGate.ZkBlinding
    "TrackBGate.ZkBlinding.finSum_zero_fn",
    "TrackBGate.ZkBlinding.finSum_congr",
    "TrackBGate.ZkBlinding.finSum_add",
    "TrackBGate.ZkBlinding.finSum_mul_left",
    "TrackBGate.ZkBlinding.finSum_mul_right",
    "TrackBGate.ZkBlinding.vanishing_blind_eval_eq",
    "TrackBGate.ZkBlinding.vanishing_blind_sum_preserved",
    "TrackBGate.ZkBlinding.vanishing_blind_off_domain_bijection",
    "TrackBGate.ZkBlinding.masked_inner_prod_decomp",
    "TrackBGate.ZkBlinding.additive_blind_involutive",
    "TrackBGate.ZkBlinding.additive_blind_bijection",
    "TrackBGate.ZkBlinding.finSum_mkZeroSumMask",
    "TrackBGate.ZkBlinding.zero_sum_mask_preserves_sum",
    # TrackBGate.CantorStreamingNtt
    "TrackBGate.CantorStreamingNtt.finSum_comm",
    "TrackBGate.CantorStreamingNtt.additive_vanish_coset_invariant",
    "TrackBGate.CantorStreamingNtt.cantor_coset_streaming_eq_full_eval",
    "TrackBGate.CantorStreamingNtt.cantorQuotMap_coset_eq",
    "TrackBGate.CantorStreamingNtt.cantor_rs_two_to_one_fold_identity",
    "TrackBGate.CantorStreamingNtt.warp_ivc_chunk_linearity",
]


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(src[i])
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def main() -> int:
    tc_text = (GATE_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    ver_proc = subprocess.run(
        ["lean", "--version"], cwd=GATE_DIR, capture_output=True, text=True, check=True
    )
    lean_ver = ver_proc.stdout.strip()
    assert "4.36.0" in lean_ver, f"Unexpected Lean version: {lean_ver}"

    lean_files = sorted(
        p for p in GATE_DIR.rglob("*.lean") if ".lake" not in p.parts
    )
    hygiene_hits: dict[str, list[str]] = {}
    for lf in lean_files:
        stripped = strip_lean_comments(lf.read_text(encoding="utf-8"))
        hits = [pat for pat in FORBIDDEN_TOKENS if re.search(pat, stripped)]
        if hits:
            hygiene_hits[str(lf.relative_to(GATE_DIR))] = hits
    if hygiene_hits:
        print(f"HYGIENE FAIL: {hygiene_hits}", file=sys.stderr)
        return 1

    build_proc = subprocess.run(
        ["lake", "build"], cwd=GATE_DIR, capture_output=True, text=True
    )
    if build_proc.returncode != 0:
        print(build_proc.stdout)
        print(build_proc.stderr, file=sys.stderr)
        return 1
    warnings_found = [
        line for line in (build_proc.stdout + "\n" + build_proc.stderr).splitlines()
        if "warning:" in line.lower()
    ]
    if warnings_found:
        print(f"WARNINGS FAIL ({len(warnings_found)}):", file=sys.stderr)
        for w in warnings_found:
            print(f"  {w}", file=sys.stderr)
        return 1

    stdin_lines = ["import TrackBGate"] + [f"#print axioms {d}" for d in AUDITED_DECLS]
    ax_proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=GATE_DIR,
        input="\n".join(stdin_lines) + "\n",
        capture_output=True,
        text=True,
    )
    if ax_proc.returncode != 0:
        print(ax_proc.stdout)
        print(ax_proc.stderr, file=sys.stderr)
        return 1

    axiom_map: dict[str, list[str]] = {}
    forbidden_axioms: dict[str, list[str]] = {}
    # Collapse line-wrapped bracketed lists in `#print axioms` output before parsing
    normalized = re.sub(r",\s*\n\s*", ", ", ax_proc.stdout)
    for line in normalized.splitlines():
        line = line.strip()
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m_none:
            axiom_map[m_none.group(1)] = []
            continue
        m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        if m_some:
            decl = m_some.group(1)
            axs = [a.strip() for a in m_some.group(2).split(",") if a.strip()]
            axiom_map[decl] = axs
            bad = [a for a in axs if a not in ALLOWED_AXIOMS]
            if bad:
                forbidden_axioms[decl] = bad

    missing = [d for d in AUDITED_DECLS if d not in axiom_map]
    if missing or forbidden_axioms:
        print(f"AXIOM AUDIT FAIL: missing={missing}, forbidden={forbidden_axioms}", file=sys.stderr)
        return 1

    result = {
        "toolchain": tc_text,
        "lean_version": lean_ver,
        "mathlib_free": True,
        "lean_files": [str(p.relative_to(GATE_DIR)) for p in lean_files],
        "hygiene_hits": hygiene_hits,
        "build_exit_code": build_proc.returncode,
        "warnings_count": len(warnings_found),
        "audited_declarations_count": len(AUDITED_DECLS),
        "all_axioms_standard": True,
        "axiom_audit": axiom_map,
    }
    OUTPUT_JSON.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        f"PASS: Lean 4.36.0 TrackBGate | {len(lean_files)} files | "
        f"{len(AUDITED_DECLS)} decls audited | 0 sorry | 0 custom axioms | "
        f"0 native_decide | {len(warnings_found)} warnings"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
