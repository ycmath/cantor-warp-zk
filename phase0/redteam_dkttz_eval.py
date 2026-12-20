#!/usr/bin/env python3
"""
Track B Phase 0 — Red-Team Proximity-Gap & DKTTZ Counterexample Evaluator
Owner: @redteam-dkttz

Pure Python stdlib (-B). Strictly zero external dependencies.
Implements:
  1. Exact Cantor Artin-Schreier binary tower Tower k (F_{2^{2^k}}) matching
     Track A's Mathlib-free Lean 4 CantorTower.lean (w_{k+1}^2 + w_{k+1} = beta_k).
  2. Concrete DKTTZ / BKR10 additive-subspace counterexamples over Cantor
     F_{2^8} (Tower 3) and F_{2^{16}} (Tower 4) demonstrating exact bad-challenge
     density collapse beyond the Johnson bound vs naive capacity conjectures.
  3. Exact combinatorial Johnson-bound verification showing DKTTZ additive
     subspaces CANNOT penetrate strictly inside delta < 1 - sqrt(rho).
  4. Exact multiplicative-group factorization audit for F_{2^{128}}^* and F_{2^{256}}^*.
  5. Quantitative soundness audit of Candidates C1-C5 across N in {2^16, 2^20, 2^24},
     rho in {1/2, 1/4, 1/8, 1/16, 1/32}, Tower 7 (F_{2^128}) vs Tower 8 (F_{2^256})
     vs Tower 9 (F_{2^512}), for Classical-128 ROM and QROM-BCS (2025/2166) 128-bit PQ.
"""

import itertools
import json
import math
import os
import random
import time

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(OUT_DIR, "redteam_dkttz_results.json")


# =============================================================================
# 1. Exact Cantor Artin-Schreier Binary Tower: Tower k = F_{2^{2^k}}
#    Matches lean4/TrackBGate/CantorTower.lean
#    w_{k+1}^2 + w_{k+1} = beta_k, where beta_0 = 1, beta_{k+1} = w_{k+1} * beta_k
# =============================================================================

def _cantor_beta(k: int) -> int:
    """Return bit-packed beta_k in Tower k (width 2^k bits)."""
    if k == 0:
        return 1
    half = 1 << (k - 1)
    return _cantor_beta(k - 1) << half


def _cantor_mul_raw(k: int, x: int, y: int) -> int:
    """Recursive Artin-Schreier multiplication on Tower k."""
    if k == 0:
        return x & y & 1
    half = 1 << (k - 1)
    mask = (1 << half) - 1
    a, b = x & mask, (x >> half) & mask
    c, d = y & mask, (y >> half) & mask
    ac = _cantor_mul_raw(k - 1, a, c)
    bd = _cantor_mul_raw(k - 1, b, d)
    # Karatsuba: (a+b)(c+d) + ac + bd = ad + bc, so ad + bc + bd = (a+b)(c+d) + ac
    ab_cd = _cantor_mul_raw(k - 1, a ^ b, c ^ d)
    hi = ab_cd ^ ac
    beta_bd = _cantor_mul_raw(k - 1, _cantor_beta(k - 1), bd)
    lo = ac ^ beta_bd
    return lo | (hi << half)


def _cantor_inv_raw(k: int, x: int) -> int:
    """Recursive quadratic tower-norm inversion on Tower k (inv(0) = 0)."""
    if k == 0:
        return x & 1
    if x == 0:
        return 0
    half = 1 << (k - 1)
    mask = (1 << half) - 1
    a, b = x & mask, (x >> half) & mask
    ab = a ^ b
    # Norm N(a + b w) = a*(a+b) + beta_{k-1} * b^2
    b2 = _cantor_mul_raw(k - 1, b, b)
    norm = _cantor_mul_raw(k - 1, a, ab) ^ _cantor_mul_raw(k - 1, _cantor_beta(k - 1), b2)
    n_inv = _cantor_inv_raw(k - 1, norm)
    lo = _cantor_mul_raw(k - 1, n_inv, ab)
    hi = _cantor_mul_raw(k - 1, n_inv, b)
    return lo | (hi << half)


# Fast lookup tables for Tower 3 (GF(256), k=3) and accelerated Tower 4 (GF(65536), k=4)
GF256_MUL = [[0] * 256 for _ in range(256)]
GF256_INV = [0] * 256
BETA3 = _cantor_beta(3)  # 0x80 (since beta_0=1, beta_1=2, beta_2=8, beta_3=128)

for _i in range(256):
    GF256_INV[_i] = _cantor_inv_raw(3, _i)
    _row = GF256_MUL[_i]
    for _j in range(256):
        _row[_j] = _cantor_mul_raw(3, _i, _j)

GF256_BETA_MUL = GF256_MUL[BETA3]


def gf256_mul(a: int, b: int) -> int:
    return GF256_MUL[a][b]


def gf256_inv(a: int) -> int:
    return GF256_INV[a]


def gf65536_mul(x: int, y: int) -> int:
    """Fast Cantor Tower 4 (GF(2^16)) multiplication using GF256 lookup tables."""
    a, b = x & 0xFF, x >> 8
    c, d = y & 0xFF, y >> 8
    ac = GF256_MUL[a][c]
    bd = GF256_MUL[b][d]
    hi = GF256_MUL[a ^ b][c ^ d] ^ ac
    lo = ac ^ GF256_BETA_MUL[bd]
    return lo | (hi << 8)


def gf65536_inv(x: int) -> int:
    """Fast Cantor Tower 4 (GF(2^16)) inversion using tower norm into GF256."""
    if x == 0:
        return 0
    a, b = x & 0xFF, x >> 8
    ab = a ^ b
    b2 = GF256_MUL[b][b]
    norm = GF256_MUL[a][ab] ^ GF256_BETA_MUL[b2]
    n_inv = GF256_INV[norm]
    return GF256_MUL[n_inv][ab] | (GF256_MUL[n_inv][b] << 8)


def verify_cantor_tower_axioms() -> dict:
    """Exhaustively verify GF(256) and spot-verify GF(65536) Cantor tower axioms."""
    # Check beta_k values
    betas = {k: _cantor_beta(k) for k in range(5)}
    # Check Artin-Schreier identity w_{k+1}^2 + w_{k+1} = beta_k for k=0..3
    for k in range(4):
        w = 1 << (1 << k)
        w2 = _cantor_mul_raw(k + 1, w, w)
        assert (w2 ^ w) == betas[k], f"Artin-Schreier failed at k={k}"
    # Exhaustive multiplicative inverse check on Tower 3 (GF(256))
    for a in range(1, 256):
        assert gf256_mul(a, gf256_inv(a)) == 1
    # Exhaustive inverse check on ALL 65535 nonzero elements of Tower 4 (GF(2^16))
    for x in range(1, 65536):
        assert gf65536_mul(x, gf65536_inv(x)) == 1
    # Verify canonical subfield embedding Tower 3 -> Tower 4 is a ring homomorphism
    rng = random.Random(20260401)
    for _ in range(500):
        a = rng.randrange(256)
        b = rng.randrange(256)
        assert gf65536_mul(a, b) == gf256_mul(a, b)
    # Verify distributivity on Tower 4
    for _ in range(500):
        a, b, c = rng.randrange(65536), rng.randrange(65536), rng.randrange(65536)
        assert gf65536_mul(a, b ^ c) == (gf65536_mul(a, b) ^ gf65536_mul(a, c))
    return {
        "tower_betas": betas,
        "gf256_exhaustive_inverses_ok": True,
        "gf65536_all_65535_inverses_ok": True,
        "canonical_embedding_homomorphism_ok": True,
        "artin_schreier_identities_k0_to_k3_ok": True,
    }


# =============================================================================
# Polynomial Utilities over GF(256) and GF(65536)
# =============================================================================

def poly_mul(p, q, mul_fn):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b:
                res[i + j] ^= mul_fn(a, b)
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_eval(p, x, mul_fn):
    acc = 0
    for c in reversed(p):
        acc = mul_fn(acc, x) ^ c
    return acc


def poly_deg(p):
    d = len(p) - 1
    while d > 0 and p[d] == 0:
        d -= 1
    return -1 if (d == 0 and p[0] == 0) else d


def poly_compose(outer, inner, mul_fn):
    """Return outer(inner(X))."""
    res = [0]
    inner_pow = [1]
    for coeff in outer:
        if coeff:
            for i, c in enumerate(inner_pow):
                if i >= len(res):
                    res.extend([0] * (i - len(res) + 1))
                if c:
                    res[i] ^= mul_fn(coeff, c)
        inner_pow = poly_mul(inner_pow, inner, mul_fn)
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def subspace_poly_gf256(subspace_elems):
    """Compute monic subspace vanishing polynomial L_V(X) = prod_{v in V} (X + v) over GF(256)."""
    p = [1]
    for v in subspace_elems:
        p = poly_mul(p, [v, 1], gf256_mul)
    return p


def lagrange_interpolate(xs, ys, mul_fn, inv_fn):
    """Exact Lagrange interpolation over a finite field returning coefficients [c0, c1, ...]."""
    k = len(xs)
    res = [0] * k
    for i in range(k):
        if ys[i] == 0:
            continue
        basis = [1]
        denom = 1
        xi = xs[i]
        for j in range(k):
            if i == j:
                continue
            basis = poly_mul(basis, [xs[j], 1], mul_fn)
            denom = mul_fn(denom, xi ^ xs[j])
        scale = mul_fn(ys[i], inv_fn(denom))
        for t, c in enumerate(basis):
            if c:
                res[t] ^= mul_fn(scale, c)
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def barycentric_weights_gf65536(xs):
    """Compute w_i = prod_{j != i} (x_i + x_j)^{-1} for subset xs in GF(65536)."""
    m = len(xs)
    ws = [0] * m
    for i in range(m):
        xi = xs[i]
        prod = 1
        for j in range(m):
            if i != j:
                prod = gf65536_mul(prod, xi ^ xs[j])
        ws[i] = gf65536_inv(prod)
    return ws


# =============================================================================
# 2. Experiment 1: Concrete DKTTZ-Style Cantor Additive-Subspace Pullback
#    Counterexamples over Tower 3 (D = GF(256)) inside Tower 4 (F_q = GF(65536))
# =============================================================================

def run_exp1_subspace_pullback() -> dict:
    """
    Demonstrates exact beyond-Johnson proximity-gap failure over Cantor binary fields:
      D = Tower 3 = F_{2^8} (N = 256), challenge field F_q = Tower 4 = F_{2^16} (q = 65536).
      Code C = RS[F_{2^16}, D, K=64] (rate rho = 1/4, deg < 64).
      Johnson bound: agreement sqrt(rho) = 0.50, distance delta_J = 0.50.
      Capacity bound: agreement rho = 0.25, distance delta_cap = 0.75.
      Naive capacity proximity-gap conjecture predicts bad-challenge density <= N/q = 256/65536 = 0.3906%.
    """
    N = 256
    q = 65536
    K = 64
    rho = K / N  # 0.25

    # --- Case 1a: d_V = 4 (|V| = 16, M = |L_V(D)| = 16, k_y = 4, A_y = 5 => alpha = 5/16 = 31.25%, delta = 68.75%) ---
    V4 = list(range(16))  # canonical Cantor F_2-subspace Tower 2 = F_16 subset F_256
    L_V4 = subspace_poly_gf256(V4)
    assert poly_deg(L_V4) == 16
    # Verify F_2-linearity of L_V4 on D = GF(256)
    L_V4_vals = [poly_eval(L_V4, x, gf256_mul) for x in range(N)]
    for x in range(0, 256, 17):
        for y in range(0, 256, 29):
            assert (L_V4_vals[x ^ y]) == (L_V4_vals[x] ^ L_V4_vals[y])
    Q16 = sorted(set(L_V4_vals))
    assert len(Q16) == 16

    # Deterministic generic words f0, f1 : Q16 -> GF(65536)
    rng = random.Random(1337001)
    f0_16 = [rng.randrange(1, q) for _ in range(16)]
    f1_16 = [rng.randrange(1, q) for _ in range(16)]
    q16_idx = {val: idx for idx, val in enumerate(Q16)}
    u0_16 = [f0_16[q16_idx[L_V4_vals[x]]] for x in range(N)]
    u1_16 = [f1_16[q16_idx[L_V4_vals[x]]] for x in range(N)]

    # Exhaustively scan ALL comb(16, 5) = 4368 5-subsets of Q16
    f0_hits = 0
    f1_hits = 0
    bad_z_to_subset = {}
    total_subsets_1a = 0
    for idxs in itertools.combinations(range(16), 5):
        total_subsets_1a += 1
        xs = [Q16[i] for i in idxs]
        ws = barycentric_weights_gf65536(xs)
        s0 = 0
        s1 = 0
        for wi, idx in zip(ws, idxs):
            s0 ^= gf65536_mul(wi, f0_16[idx])
            s1 ^= gf65536_mul(wi, f1_16[idx])
        if s0 == 0:
            f0_hits += 1
        if s1 == 0:
            f1_hits += 1
        if s1 != 0:
            z = gf65536_mul(s0, gf65536_inv(s1))
            if z not in bad_z_to_subset:
                bad_z_to_subset[z] = idxs

    assert total_subsets_1a == math.comb(16, 5) == 4368
    assert f0_hits == 0 and f1_hits == 0, "Expected u0, u1 to have 0 pullback 5-agreements"

    # Directly verify a sample of 200 distinct bad challenges z (and check degree + exact N=256 agreement!)
    # In fact, verifying 250 full compositions is fast (~0.3s) and we also verify every z on Q16 (which guarantees 16x agreement on D!).
    verified_on_Q16 = 0
    for z, idxs in bad_z_to_subset.items():
        xs4 = [Q16[i] for i in idxs[:4]]
        ys4 = [f0_16[i] ^ gf65536_mul(z, f1_16[i]) for i in idxs[:4]]
        pz = lagrange_interpolate(xs4, ys4, gf65536_mul, gf65536_inv)
        assert poly_deg(pz) <= 3
        # Check exact agreement on all 16 quotient points (each represents a full coset of 16 points in D)
        q_agree = sum(
            1 for i in range(16)
            if poly_eval(pz, Q16[i], gf65536_mul) == (f0_16[i] ^ gf65536_mul(z, f1_16[i]))
        )
        assert q_agree >= 5
        verified_on_Q16 += 1

    # Also explicitly expand P_z(x) = p_z(L_V4(x)) as a univariate degree-<64 polynomial on D (N=256) for 50 distinct bad z
    L_V4_in_65536 = list(L_V4)
    full_D_verified = 0
    min_full_D_agree = N
    max_poly_deg = -1
    for z in list(bad_z_to_subset.keys())[:50]:
        idxs = bad_z_to_subset[z]
        xs4 = [Q16[i] for i in idxs[:4]]
        ys4 = [f0_16[i] ^ gf65536_mul(z, f1_16[i]) for i in idxs[:4]]
        pz = lagrange_interpolate(xs4, ys4, gf65536_mul, gf65536_inv)
        Pz = poly_compose(pz, L_V4_in_65536, gf65536_mul)
        degP = poly_deg(Pz)
        assert degP < K, f"Codeword degree {degP} >= K={K}"
        max_poly_deg = max(max_poly_deg, degP)
        agree_D = sum(
            1 for x in range(N)
            if poly_eval(Pz, x, gf65536_mul) == (u0_16[x] ^ gf65536_mul(z, u1_16[x]))
        )
        assert agree_D >= 80
        min_full_D_agree = min(min_full_D_agree, agree_D)
        full_D_verified += 1

    naive_cap_pred = N / q
    measured_density_1a = len(bad_z_to_subset) / q
    # Exact union bound that random coset-constant words u0, u1 match ANY (even non-pullback!) deg<64 poly on >=80 pts:
    # A subset S of size 80 imposes 80-64 = 16 independent linear constraints in F_q for non-pullback polynomials.
    log2_comb_256_80 = math.log2(math.comb(N, 80))
    log2_nonpullback_single_ub = log2_comb_256_80 - 16.0 * math.log2(q)   # ~ -30.6
    log2_nonpullback_corr_ub = log2_comb_256_80 - 32.0 * math.log2(q)     # ~ -286.6

    # --- Case 1b: d_V = 3 (|V| = 8, M = 32, k_y = 8, A_y = 9 => alpha = 9/32 = 28.125%, delta = 71.875%) ---
    V3 = list(range(8))
    L_V3 = subspace_poly_gf256(V3)
    assert poly_deg(L_V3) == 8
    L_V3_vals = [poly_eval(L_V3, x, gf256_mul) for x in range(N)]
    Q32 = sorted(set(L_V3_vals))
    assert len(Q32) == 32

    rng_b = random.Random(1337002)
    f0_32 = [rng_b.randrange(1, q) for _ in range(32)]
    f1_32 = [rng_b.randrange(1, q) for _ in range(32)]

    # Sample 45,000 deterministic 9-subsets of Q32 (out of comb(32,9) = 28,048,800) to witness massive field saturation!
    bad_z_32 = {}
    samples_1b = 45000
    for _ in range(samples_1b):
        idxs = tuple(sorted(rng_b.sample(range(32), 9)))
        xs = [Q32[i] for i in idxs]
        ws = barycentric_weights_gf65536(xs)
        s0 = 0
        s1 = 0
        for wi, idx in zip(ws, idxs):
            s0 ^= gf65536_mul(wi, f0_32[idx])
            s1 ^= gf65536_mul(wi, f1_32[idx])
        if s1 != 0:
            z = gf65536_mul(s0, gf65536_inv(s1))
            if z not in bad_z_32:
                bad_z_32[z] = idxs

    # Explicitly verify 25 distinct bad challenges from Case 1b on full D (N=256, deg < 64, agree >= 72/256)
    q32_idx = {val: idx for idx, val in enumerate(Q32)}
    u0_32 = [f0_32[q32_idx[L_V3_vals[x]]] for x in range(N)]
    u1_32 = [f1_32[q32_idx[L_V3_vals[x]]] for x in range(N)]
    full_D_verified_1b = 0
    for z in list(bad_z_32.keys())[:25]:
        idxs = bad_z_32[z]
        xs8 = [Q32[i] for i in idxs[:8]]
        ys8 = [f0_32[i] ^ gf65536_mul(z, f1_32[i]) for i in idxs[:8]]
        pz = lagrange_interpolate(xs8, ys8, gf65536_mul, gf65536_inv)
        Pz = poly_compose(pz, list(L_V3), gf65536_mul)
        assert poly_deg(Pz) < K
        agree_D = sum(
            1 for x in range(N)
            if poly_eval(Pz, x, gf65536_mul) == (u0_32[x] ^ gf65536_mul(z, u1_32[x]))
        )
        assert agree_D >= 72
        full_D_verified_1b += 1

    measured_density_1b_lower_bound = len(bad_z_32) / q

    # --- Case 1c: Cryptographic-Scale Analytical Extrapolation on F_{2^{128}} (N = 2^20, rho = 1/4) ---
    crypto_scale = []
    N_big = 1 << 20
    q_bits = 128
    naive_bits = q_bits - 20  # N / 2^128 = 2^{-108}
    for M in [16, 32, 64, 128, 256, 512]:
        k_y = M // 4
        A_y = k_y + 1
        alpha = A_y / M
        delta = 1.0 - alpha
        comb_val = math.comb(M, A_y)
        log2_comb = math.log2(comb_val)
        # Expected bad fraction ~ 1 - exp(-comb(M, A_y) / 2^128)
        if log2_comb >= q_bits:
            eff_soundness_bits = 0.0
            density_note = "~1.0 (total collapse: comb >> 2^128)"
        else:
            eff_soundness_bits = round(q_bits - log2_comb, 2)
            density_note = f"~2^(-{eff_soundness_bits:.2f})"
        crypto_scale.append({
            "M_quotient_size": M,
            "subspace_V_size": N_big // M,
            "agreement_alpha": alpha,
            "distance_delta": delta,
            "slack_from_capacity_eta": round(alpha - 0.25, 6),
            "log2_comb_M_ky_plus_1": round(log2_comb, 2),
            "naive_capacity_soundness_bits": naive_bits,
            "actual_pullback_soundness_bits_F2_128": eff_soundness_bits,
            "soundness_loss_bits": round(naive_bits - eff_soundness_bits, 2),
            "density_note": density_note,
        })

    return {
        "case_1a_F256_in_F65536_M16": {
            "N": N, "K": K, "rho": rho, "q": q,
            "subspace_dim": 4, "V_size": 16, "M": 16,
            "agreement_fraction": 5 / 16,
            "distance_delta": 11 / 16,
            "johnson_distance": 0.50,
            "capacity_distance": 0.75,
            "total_5_subsets_scanned": total_subsets_1a,
            "u0_pullback_5_agreements": f0_hits,
            "u1_pullback_5_agreements": f1_hits,
            "exact_distinct_bad_challenges": len(bad_z_to_subset),
            "all_verified_on_Q16": verified_on_Q16,
            "full_D_polynomial_verified_count": full_D_verified,
            "max_verified_codeword_deg": max_poly_deg,
            "min_verified_D_agreement": min_full_D_agree,
            "measured_bad_density": round(measured_density_1a, 6),
            "naive_capacity_prediction_N_over_q": round(naive_cap_pred, 6),
            "violation_factor_over_N_over_q": round(len(bad_z_to_subset) / N, 2),
            "log2_nonpullback_single_word_union_bound": round(log2_nonpullback_single_ub, 2),
            "log2_nonpullback_correlated_union_bound": round(log2_nonpullback_corr_ub, 2),
        },
        "case_1b_F256_in_F65536_M32": {
            "N": N, "K": K, "rho": rho, "q": q,
            "subspace_dim": 3, "V_size": 8, "M": 32,
            "agreement_fraction": 9 / 32,
            "distance_delta": 23 / 32,
            "total_9_subsets_comb": math.comb(32, 9),
            "subsets_sampled": samples_1b,
            "distinct_bad_challenges_witnessed": len(bad_z_32),
            "full_D_polynomial_verified_count": full_D_verified_1b,
            "witnessed_bad_density_lower_bound": round(measured_density_1b_lower_bound, 6),
            "naive_capacity_prediction_N_over_q": round(naive_cap_pred, 6),
            "violation_factor_lower_bound": round(len(bad_z_32) / N, 2),
        },
        "case_1c_crypto_scale_F2_128_N_2pow20": crypto_scale,
    }


# =============================================================================
# 3. Experiment 2: Exact BKR10 Subspace-Polynomial List Explosion &
#    Trace-Hyperplane Johnson-Boundary Obstruction over Cantor F_{2^8}
# =============================================================================

def qbinom2(n: int, k: int) -> int:
    """Exact Gaussian binomial coefficient [n choose k]_2."""
    num = 1
    den = 1
    for i in range(k):
        num *= (1 << (n - i)) - 1
        den *= (1 << (k - i)) - 1
    return num // den


def run_exp2_bkr10_and_johnson_wall() -> dict:
    """
    1. Exact BKR10 characteristic-2 subspace-polynomial list explosion over Cantor GF(256):
       N = 256, K = 17 (deg <= 16, rho = 17/256 = 6.64%, Johnson agreement sqrt(rho) = 25.77%).
       For single word u(x) = x^32, EVERY 5-dim F_2-subspace W subset GF(256) and every coset
       W + a gives a distinct codeword p_{W+a}(x) of deg <= 16 matching u(x) on 32/256 = 12.5%!
       Total distinct codewords in decoding ball = [8 choose 5]_2 * 8 = 777,240!
    2. Exact combinatorial Johnson bound verification above sqrt(N(K-1)) = 64.
    3. Exact Cantor GF(256) trace-hyperplane line u_0(x) = x^128, u_1(x) = x^64 at K = 64 (rho = 1/4):
       For ALL 255 nonzero z in GF(256)^*, u_0 + z u_1 matches TWO deg<=32 codewords on 128/256 = 50% (Johnson wall!).
    """
    N = 256
    K = 17  # deg <= 16

    # Precompute powers x^32, x^64, x^128 on GF(256)
    def pow256(x, e):
        r = 1
        b = x
        while e:
            if e & 1:
                r = gf256_mul(r, b)
            b = gf256_mul(b, b)
            e >>= 1
        return r

    x32 = [pow256(x, 32) for x in range(N)]
    x64 = [pow256(x, 64) for x in range(N)]
    x128 = [pow256(x, 128) for x in range(N)]

    # Build 60 distinct random 5-dim F_2-subspaces of GF(256) and verify every coset gives a valid deg<=16 codeword!
    rng = random.Random(20260402)
    seen_subspaces = set()
    verified_codewords = set()
    while len(seen_subspaces) < 60:
        # Pick 5 linearly independent vectors over F_2 in 0..255
        basis = []
        span = {0}
        while len(basis) < 5:
            v = rng.randrange(1, 256)
            if v not in span:
                basis.append(v)
                span = span | {s ^ v for s in span}
        key = frozenset(span)
        if key in seen_subspaces:
            continue
        seen_subspaces.add(key)
        LW = subspace_poly_gf256(sorted(span))
        assert poly_deg(LW) == 32 and LW[32] == 1
        # p_W(x) = L_W(x) + x^32 has deg <= 16!
        pW = LW[:32]
        assert poly_deg(pW) <= 16
        # Check all 8 distinct coset values c in L_W(GF(256))
        coset_vals = sorted(set(poly_eval(LW, x, gf256_mul) for x in range(N)))
        assert len(coset_vals) == 8
        for c in coset_vals:
            pc = list(pW)
            pc[0] ^= c
            assert poly_deg(pc) <= 16
            agree = sum(1 for x in range(N) if poly_eval(pc, x, gf256_mul) == x32[x])
            assert agree == 32
            verified_codewords.add(tuple(pc[:17]))

    assert len(verified_codewords) == 60 * 8 == 480
    exact_total_bkr10_list_size = qbinom2(8, 5) * 8  # 97155 * 8 = 777240

    # Combinatorial Johnson cap for A > sqrt(N*(K-1)) = 64
    johnson_caps = []
    for A in [65, 68, 72, 80, 96, 128]:
        L_max = (N * (A - (K - 1))) // (A * A - N * (K - 1))
        johnson_caps.append({
            "agreement_A": A,
            "alpha": round(A / N, 4),
            "distance_delta": round(1.0 - A / N, 4),
            "proved_johnson_max_list_size": L_max,
        })

    # Trace-hyperplane line over GF(256): u0(x) = x^128, u1(x) = x^64, K = 64 (rho = 1/4)
    # Cantor absolute trace Tr(a) = (a >> 7) & 1? Let's compute exact field trace sum_{i=0}^7 x^{2^i}
    trace256 = []
    for x in range(N):
        t = 0
        cur = x
        for _ in range(8):
            t ^= cur
            cur = gf256_mul(cur, cur)
        assert t in (0, 1)
        trace256.append(t)

    # For every a in GF(256)^*, W_a = {x : Tr(a*x) = 0} has size 128 and L_{W_a}(x) = x^128 + z*x^64 + p(x) (deg p <= 32)
    z_trace_hits = set()
    for a in range(1, 256):
        # Monic polynomial from Tr(a*x) = sum_{i=0}^7 a^{2^i} x^{2^i}: divide by a^{128}
        a128 = pow256(a, 128)
        inv_a128 = gf256_inv(a128)
        z = gf256_mul(pow256(a, 64), inv_a128)
        # p(x) = sum_{i=0}^5 (a^{2^i} / a^{128}) x^{2^i}, deg <= 32 < 64
        p_coeffs = [0] * 33
        for i in range(6):
            p_coeffs[1 << i] = gf256_mul(pow256(a, 1 << i), inv_a128)
        assert poly_deg(p_coeffs) <= 32
        agree_coset0 = sum(
            1 for x in range(N)
            if poly_eval(p_coeffs, x, gf256_mul) == (x128[x] ^ gf256_mul(z, x64[x]))
        )
        # Second coset shifts constant term by inv_a128
        p_coeffs2 = list(p_coeffs)
        p_coeffs2[0] ^= inv_a128
        agree_coset1 = sum(
            1 for x in range(N)
            if poly_eval(p_coeffs2, x, gf256_mul) == (x128[x] ^ gf256_mul(z, x64[x]))
        )
        assert agree_coset0 == 128 and agree_coset1 == 128
        z_trace_hits.add(z)

    assert len(z_trace_hits) == 255

    # Asymptotic BKR10 superpolynomial scaling check: N = 2^r, K = 2^{r/2} + 1, A = 2^{r/2 + 1}
    bkr10_scaling = []
    for r in [8, 12, 16, 20, 24]:
        # Let d_W = r // 2 + 1, K = 2^(d_W - 1) + 1 => alpha = 2^(d_W - r), rho ~ 2^(d_W - 1 - r)
        dW = r // 2 + 1
        list_sz = qbinom2(r, dW) * (1 << (r - dW))
        bkr10_scaling.append({
            "r_log2_N": r,
            "N": 1 << r,
            "K": (1 << (dW - 1)) + 1,
            "subspace_dim_dW": dW,
            "alpha": (1 << dW) / (1 << r),
            "johnson_sqrt_rho": round(math.sqrt(((1 << (dW - 1)) + 1) / (1 << r)), 6),
            "log2_exact_list_size": round(math.log2(list_sz), 2),
            "ratio_log2_list_over_log2_N": round(math.log2(list_sz) / r, 2),
        })

    return {
        "bkr10_gf256_exact": {
            "N": N, "K": K, "rho": round(K / N, 6),
            "johnson_agreement_sqrt_rho": round(math.sqrt(K / N), 6),
            "tested_agreement_alpha": 32 / N,
            "tested_distance_delta": 1.0 - 32 / N,
            "subspaces_explicitly_verified": 60,
            "distinct_deg_le_16_codewords_explicitly_verified": len(verified_codewords),
            "exact_total_distinct_codewords_in_ball": exact_total_bkr10_list_size,
            "exact_gaussian_qbinom_8_5": qbinom2(8, 5),
        },
        "johnson_wall_caps_N256_K17": johnson_caps,
        "trace_hyperplane_line_gf256": {
            "N": N, "K": 64, "rho": 0.25,
            "distinct_bad_z_in_GF256_star": len(z_trace_hits),
            "cosets_per_z": 2,
            "agreement_per_coset": 128,
            "agreement_fraction": 0.50,
            "codeword_max_deg": 32,
            "note": "Hits exact Johnson boundary (50% agreement) for all 255/256 challenges in base field F_{2^8}.",
        },
        "bkr10_superpolynomial_scaling": bkr10_scaling,
    }


# =============================================================================
# 4. Multiplicative Group Factorization Audit (F_{2^128}^* and F_{2^256}^*)
# =============================================================================

def audit_binary_mult_groups() -> dict:
    n128 = (1 << 128) - 1
    f128 = [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721]
    prod128 = 1
    for p in f128:
        prod128 *= p
    assert prod128 == n128
    assert all(p % 2 == 1 for p in f128)

    n256 = (1 << 256) - 1
    assert n256 % n128 == 0
    f256_extra = [59649589127497217, 5704689200685129054721]
    prod256_extra = 1
    for p in f256_extra:
        prod256_extra *= p
    assert prod256_extra == (1 << 128) + 1
    assert prod128 * prod256_extra == n256
    assert n256 % 2 == 1

    return {
        "order_F2_128_star": str(n128),
        "prime_factors_2pow128_minus_1": f128,
        "all_factors_odd_128": True,
        "power_of_2_mult_subgroup_exists_128": False,
        "fermat_smooth_product_3_to_65537": 3 * 5 * 17 * 257 * 65537,
        "prime_factors_2pow128_plus_1": f256_extra,
        "power_of_2_mult_subgroup_exists_256": False,
    }


# =============================================================================
# 5. Exact Quantitative Audit of Candidates C1-C5 (ROM-128 & QROM-BCS 2025/2166)
# =============================================================================

def bciks20_johnson_log2_eps(n: int, rho: float, q_bits: int, m: int) -> tuple:
    """
    Exact BCIKS20 Theorem 1.4 / 6.1 Johnson bound proximity-gap error for affine lines:
      delta = 1 - sqrt(rho) - sqrt(rho)/(2m),  m >= 3
      eps = ((m + 0.5)^7 / (3 * rho^(3/2))) * (n^2 / q)
    Returns (delta, log2_eps).
    """
    delta = 1.0 - math.sqrt(rho) - math.sqrt(rho) / (2.0 * m)
    prefactor = ((m + 0.5) ** 7) / (3.0 * (rho ** 1.5))
    log2_eps = math.log2(prefactor) + 2.0 * math.log2(n) - q_bits
    return delta, log2_eps


def queries_needed(delta: float, target_bits: float) -> int:
    """Smallest integer q such that (1 - delta)^q <= 2^{-target_bits}."""
    if delta <= 0.0:
        return 10**9
    return math.ceil(target_bits / (-math.log2(1.0 - delta)))


def build_candidate_tables() -> dict:
    """
    Evaluate all 5 candidates across N in {2^16, 2^20, 2^24}, rho in {1/2, 1/4, 1/8, 1/16, 1/32}.
    Security targets:
      - Classical ROM 128-bit: eps_rbr <= 2^-128, query error (1-delta)^q <= 2^-128
      - QROM-BCS (2025/2166) 128-bit PQ:
          Because straightline QROM-BCS has total error O((Q+1)^2 * eps_rbr) + O(Q^3 / 2^h_merkle),
          we report BOTH:
            (a) Standard 128-bit PQ (64-bit QROM query budget Q=2^64, or Grover sqrt):
                eps_rbr <= 2^-128 gives Q_break = 2^64 (64-bit quantum!),
            (b) Strict 128-bit PQ (Grover-resistant QROM query complexity Q >= 2^128,
                requiring eps_rbr <= 2^-256 and 256-bit Merkle digests; note BHT collision
                at h=256 is Q=2^85.3, so 256b Merkle gives 85b BHT / 128b preimage & collapsing).
    """
    rates = [0.5, 0.25, 0.125, 0.0625, 0.03125]
    witness_sizes = [1 << 16, 1 << 20, 1 << 24]

    # Detailed C2 (BCIKS20 Johnson) & C4a (2026/2863 Affine Combiner) parameter sweep
    # Use optimal integer m >= 3 minimizing queries while keeping eps small; specifically evaluate m=4 and m=6
    sweep = []
    for N_wit in witness_sizes:
        for rho in rates:
            n_dom = int(round(N_wit / rho))
            # Pick m=4 (tight Johnson slack eta = sqrt(rho)/8) for clean uniform comparison
            m = 4
            delta_j, log2_eps_bciks_128 = bciks20_johnson_log2_eps(n_dom, rho, 128, m)
            _, log2_eps_bciks_256 = bciks20_johnson_log2_eps(n_dom, rho, 256, m)
            _, log2_eps_bciks_512 = bciks20_johnson_log2_eps(n_dom, rho, 512, m)

            # Unique decoding BCIKS20 (n / q)
            delta_ud = (1.0 - rho) / 2.0
            log2_eps_ud_128 = math.log2(n_dom) - 128.0
            log2_eps_ud_256 = math.log2(n_dom) - 256.0

            # 2026/2863 Affine Combiner at same Johnson radius delta_j (1/n agreement loss):
            # O_{rho,eta}(1/q + n^2/q^2). We explicitly account for a conservative constant
            # C(rho, eta) = 2^20 (flagged in report as asymptotic constant audit item!).
            c_2863_bits = 20.0
            log2_eps_2863_128 = max(c_2863_bits - 128.0, c_2863_bits + 2.0 * math.log2(n_dom) - 256.0)
            log2_eps_2863_256 = max(c_2863_bits - 256.0, c_2863_bits + 2.0 * math.log2(n_dom) - 512.0)

            # Query counts for proved Johnson radius delta_j (no PoW grinding)
            q_rom128_j = queries_needed(delta_j, 128.0)
            q_qrom256_j = queries_needed(delta_j, 256.0)
            # With 20-bit classical PoW (10-bit QROM Grover PoW!)
            q_rom128_j_pow20 = queries_needed(delta_j, 108.0)
            q_qrom256_j_pow20 = queries_needed(delta_j, 236.0)  # 20b PoW = 20b classical = 10b Grover = 20b off eps_rbr^(1/2)? Wait: (Q+1)^2 * 2^-20 * eps_rbr => saves 20b on eps_rbr = 10b quantum!

            # Query counts for unique decoding
            q_rom128_ud = queries_needed(delta_ud, 128.0)
            q_qrom256_ud = queries_needed(delta_ud, 256.0)

            # Conjectural capacity (KILLED - for comparison only!)
            delta_cap = 1.0 - rho - 0.01
            q_rom128_cap_killed = queries_needed(delta_cap, 128.0)

            sweep.append({
                "N_witness": N_wit,
                "log2_N": int(math.log2(N_wit)),
                "rho": rho,
                "inv_rho": int(round(1.0 / rho)),
                "n_domain": n_dom,
                "log2_n": int(math.log2(n_dom)),
                "m_johnson": m,
                "delta_unique_decoding": round(delta_ud, 5),
                "delta_johnson_m4": round(delta_j, 5),
                "delta_johnson_limit": round(1.0 - math.sqrt(rho), 5),
                "delta_capacity_KILLED": round(1.0 - rho, 5),
                "bciks20_ud_bits_F2_128": round(-log2_eps_ud_128, 2),
                "bciks20_ud_bits_F2_256": round(-log2_eps_ud_256, 2),
                "bciks20_johnson_bits_F2_128": round(-log2_eps_bciks_128, 2),
                "bciks20_johnson_bits_F2_256": round(-log2_eps_bciks_256, 2),
                "bciks20_johnson_bits_F2_256_2rep": round(-2.0 * log2_eps_bciks_256, 2),
                "bciks20_johnson_bits_F2_512": round(-log2_eps_bciks_512, 2),
                "affine2863_johnson_bits_F2_128_conservC20": round(-log2_eps_2863_128, 2),
                "affine2863_johnson_bits_F2_256_conservC20": round(-log2_eps_2863_256, 2),
                "affine2863_johnson_bits_F2_256_2rep_conservC20": round(-2.0 * log2_eps_2863_256, 2),
                "queries_johnson_ROM128_noPoW": q_rom128_j,
                "queries_johnson_ROM128_20bPoW": q_rom128_j_pow20,
                "queries_johnson_QROM256rbr_noPoW": q_qrom256_j,
                "queries_johnson_QROM256rbr_20bPoW": q_qrom256_j_pow20,
                "queries_ud_ROM128_noPoW": q_rom128_ud,
                "queries_ud_QROM256rbr_noPoW": q_qrom256_ud,
                "queries_capacity_KILLED_ROM128": q_rom128_cap_killed,
            })

    # Candidate Summary Verdicts (C1-C5)
    candidates = [
        {
            "id": "C1",
            "name": "Naive Cantor Additive-RS at Capacity 1 - rho (Conjectural)",
            "verdict": "KILLED",
            "proved_radius": "NONE (disproved beyond 1 - sqrt(rho))",
            "proved_eps_gap": "DISPROVED (collapses to O(1) over F_{2^128} at eta <= 1/256)",
            "folding_factor": "2^b (Cantor additive coset)",
            "field_constraints": "Cantor binary tower F_{2^{2^k}}",
            "cantor_ntt_compatible": True,
            "invariants_I1_I5": True,
            "kill_reason": "Disproved by DKTTZ (2026), Crites-Stewart (2025/2046), Diamond-Gruen (2025/2010), BKR10, and directly falsified in Exp 1 & Exp 2.",
        },
        {
            "id": "C2",
            "name": "Pure Cantor Additive-RS at Proved Johnson Bound 1 - sqrt(rho) (BCIKS20)",
            "verdict": "SURVIVES_WITH_TOWER8_UPGRADE (KILLED on single-challenge F_{2^128})",
            "proved_radius": "1 - sqrt(rho) - sqrt(rho)/(2m) (m >= 3)",
            "proved_eps_gap": "((m+1/2)^7 / (3*rho^(3/2))) * (n^2 / q) [explicit constants!]",
            "folding_factor": "2^b (Cantor additive coset, e.g. b=1..4)",
            "field_constraints": "KILLED on single-challenge Tower 7 (F_{2^128}: ~64b at N=2^20, rho=1/8). SURVIVES on Tower 8 (F_{2^256}: ~192b single / ~384b with 2-rep) or Tower 9 (F_{2^512}: ~448b).",
            "cantor_ntt_compatible": True,
            "invariants_I1_I5": True,
            "kill_reason": None,
        },
        {
            "id": "C3",
            "name": "Folded-RS / Multiplicative Subspace-Design Codes (Goyal-Guruswami STOC26 / Chen-Zhang / JL26)",
            "verdict": "KILLED_FOR_CANTOR_BINARY_TOWER",
            "proved_radius": "1 - rho - eta (capacity, multiplicative FRS only)",
            "proved_eps_gap": "poly(n, s, 1/eta) / q (multiplicative shift gamma of order >= n)",
            "folding_factor": "s >= Theta(1/eta) to O(1/eta^2) (e.g. s = 16..64 => 256-2048 B/leaf blowup!)",
            "field_constraints": "F_{2^128}^* and F_{2^256}^* have ZERO power-of-2 multiplicative subgroups (2^128-1 = 3*5*17*257*641*65537*274177*6700417*67280421310721, all odd!). Additive folding is an involution (order 2) and breaks the FRS subspace-design theorem.",
            "cantor_ntt_compatible": False,
            "invariants_I1_I5": True,
            "kill_reason": "Incompatible with Cantor additive NTT & binary hypercube folding; zero power-of-2 multiplicative subgroups in char 2; additive folding breaks FRS subspace-design capacity; s-fold leaf blowup defeats compact PQ proofs & streaming RAM.",
        },
        {
            "id": "C4a",
            "name": "Affine Combiners for RS Proximity Gaps (2026/2863, Chiesa-Weissenberg-Yogev-Zheng)",
            "verdict": "SURVIVES_PRIMARY (with Tower 8 F_{2^256} challenges)",
            "proved_radius": "1 - sqrt(rho) - eta (Johnson bound, with 1/n agreement loss)",
            "proved_eps_gap": "O_{rho,eta}(1/q + n^2/q^2) — factor n^2 improvement over BCIKS20!",
            "folding_factor": "2^b (affine combiner f(x) + (alpha + beta*x)*g(x), 2 challenges/step)",
            "field_constraints": "Holds over ALL finite fields & arbitrary domains including char-2 Cantor additive subspaces! Needs Tower 8 (F_{2^256}) for >200b single / >400b 2-rep QROM-128 (flag asymptotic constant C(rho,eta) for explicit extraction).",
            "cantor_ntt_compatible": True,
            "invariants_I1_I5": True,
            "kill_reason": None,
        },
        {
            "id": "C4b",
            "name": "WARP Hash-Based Accumulation (2025/753, Bunz-Chiesa-Fenzi-Wang)",
            "verdict": "HYBRID_SURVIVES_WITH_CANTOR_RS (Generic Spielman-WARP KILLED for compact proofs)",
            "proved_radius": "Erasure-based straightline RBR IORP: Delta_min/3 (~0.04) for generic linear-time codes; upgrades to 1 - sqrt(rho) - eta when instantiated with Cantor-RS + C2/C4a!",
            "proved_eps_gap": "Inherits underlying linear-code proximity gap + straightline erasure extraction (char-2 native).",
            "folding_factor": "k-to-1 linear folding (char-2 native)",
            "field_constraints": "Any sufficiently large field (char 2 valid); Tower 8 (F_{2^256}) challenges for QROM-BCS 2025/2166.",
            "cantor_ntt_compatible": True,
            "invariants_I1_I5": True,
            "kill_reason": "Generic Spielman/expander instantiation has delta <= 0.05 => 1,730 classical / 3,460 QROM queries (KILLED for compact proofs); Cantor-RS instantiation SURVIVES.",
        },
        {
            "id": "C5a",
            "name": "Interleaved / Tensor-Product Codes (Ligero / Brakedown)",
            "verdict": "KILLED_FOR_COMPACT_PROOFS",
            "proved_radius": "Ligero: (1-rho)/3 to 1-sqrt(rho) (RS rows); Brakedown: Delta_min/3 (~0.04)",
            "proved_eps_gap": "O(n/q) (unique decoding) or BCIKS20 Johnson",
            "folding_factor": "Row-folding of sqrt(N) x sqrt(N) matrix",
            "field_constraints": "Char-2 compatible, but O(sqrt(N)) proof-size floor (100-500+ KB at N=2^20).",
            "cantor_ntt_compatible": True,
            "invariants_I1_I5": True,
            "kill_reason": "O(sqrt(N)) proof size floor fundamentally violates compact proof target; Brakedown also suffers tiny distance query explosion.",
        },
        {
            "id": "C5b",
            "name": "Binary-Tower BaseFold-Cantor / FRI-Binius (2023/1705, 2024/504, 2024/1571)",
            "verdict": "SURVIVES_UNIFIED_WITH_C2_C4 (with Tower 8 F_{2^256} challenges)",
            "proved_radius": "1 - sqrt(rho) - eta (proved list-decoding BaseFold over RS foldable codes, 2024/1571; unique decoding (1-rho)/2 for general foldable codes)",
            "proved_eps_gap": "Inherits BCIKS20 Johnson (or C4a 2026/2863 affine combiner) + sumcheck 2*log2(N)/q",
            "folding_factor": "2^b coupled multilinear sumcheck + Cantor additive-NTT folding",
            "field_constraints": "100% native to Cantor binary towers F_2 subset ... subset F_{2^128} subset F_{2^256}; requires Tower 8 (F_{2^256}) challenges for 128-bit QROM-BCS.",
            "cantor_ntt_compatible": True,
            "invariants_I1_I5": True,
            "kill_reason": None,
        },
    ]

    # Also provide optimal-m sensitivity table for N = 2^20 across m in {3, 4, 6, 8, 12}
    m_sensitivity = []
    N_ref = 1 << 20
    for rho in [0.25, 0.125, 0.0625, 0.03125]:
        n_dom = int(round(N_ref / rho))
        for m in [3, 4, 6, 8, 12]:
            d_j, l2_128 = bciks20_johnson_log2_eps(n_dom, rho, 128, m)
            _, l2_256 = bciks20_johnson_log2_eps(n_dom, rho, 256, m)
            _, l2_512 = bciks20_johnson_log2_eps(n_dom, rho, 512, m)
            m_sensitivity.append({
                "N_witness": N_ref,
                "inv_rho": int(round(1.0 / rho)),
                "m": m,
                "delta_johnson": round(d_j, 5),
                "bciks_bits_F2_128": round(-l2_128, 2),
                "bciks_bits_F2_256": round(-l2_256, 2),
                "bciks_bits_F2_256_2rep": round(-2.0 * l2_256, 2),
                "bciks_bits_F2_512": round(-l2_512, 2),
                "q_ROM128_noPoW": queries_needed(d_j, 128.0),
                "q_QROM256rbr_noPoW": queries_needed(d_j, 256.0),
                "q_QROM256rbr_20bPoW": queries_needed(d_j, 236.0),
            })

    return {
        "candidates": candidates,
        "parameter_sweep": sweep,
        "m_sensitivity_N_2pow20": m_sensitivity,
    }


def main():
    t0 = time.time()
    os.makedirs(OUT_DIR, exist_ok=True)

    print("[1/4] Verifying Cantor Artin-Schreier Tower axioms (GF(256) & GF(65536))...")
    tower_check = verify_cantor_tower_axioms()
    print("      PASS:", tower_check)

    print("[2/4] Running Exp 1: Cantor additive-subspace pullback DKTTZ counterexamples...")
    exp1 = run_exp1_subspace_pullback()
    c1a = exp1["case_1a_F256_in_F65536_M16"]
    c1b = exp1["case_1b_F256_in_F65536_M32"]
    print(f"      Case 1a (N=256, K=64, M=16, alpha=31.25%, delta=68.75%): "
          f"{c1a['exact_distinct_bad_challenges']}/{c1a['q']} bad z ({c1a['measured_bad_density']*100:.2f}%) "
          f"vs naive N/q={c1a['naive_capacity_prediction_N_over_q']*100:.4f}% "
          f"({c1a['violation_factor_over_N_over_q']}x violation!)")
    print(f"      Case 1b (N=256, K=64, M=32, alpha=28.125%, delta=71.875%): "
          f">={c1b['distinct_bad_challenges_witnessed']}/{c1b['q']} bad z "
          f"(>={c1b['witnessed_bad_density_lower_bound']*100:.2f}%) "
          f"vs naive N/q={c1b['naive_capacity_prediction_N_over_q']*100:.4f}% "
          f"(>={c1b['violation_factor_lower_bound']}x collapse!)")

    print("[3/4] Running Exp 2: BKR10 subspace-polynomial list explosion & Johnson wall...")
    exp2 = run_exp2_bkr10_and_johnson_wall()
    bkr = exp2["bkr10_gf256_exact"]
    tr = exp2["trace_hyperplane_line_gf256"]
    print(f"      BKR10 GF(256) (K=17, alpha=12.5% < sqrt(rho)=25.77%): "
          f"{bkr['exact_total_distinct_codewords_in_ball']:,} codewords in ball "
          f"({bkr['distinct_deg_le_16_codewords_explicitly_verified']} explicitly verified; "
          f"vs Johnson cap L<=7 at alpha=31.25%)")
    print(f"      Trace-hyperplane GF(256) (K=64, rho=1/4): "
          f"{tr['distinct_bad_z_in_GF256_star']}/255 nonzero z hit 50% agreement (2 cosets each).")

    print("[4/4] Running Exp 3: Binary mult-group audit & C1-C5 quantitative soundness tables...")
    mult_audit = audit_binary_mult_groups()
    tables = build_candidate_tables()

    elapsed = round(time.time() - t0, 3)
    results = {
        "meta": {
            "owner": "@redteam-dkttz",
            "track": "Track B Phase 0 (Post-DKTTZ Cantor-WARP)",
            "elapsed_seconds": elapsed,
        },
        "tower_axioms": tower_check,
        "exp1_subspace_pullback_counterexamples": exp1,
        "exp2_bkr10_and_johnson_wall": exp2,
        "exp3_binary_mult_group_audit": mult_audit,
        "exp4_candidates_and_parameter_sweep": tables,
    }

    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\n[DONE] Wrote verified results to {OUT_JSON} in {elapsed}s.")

    # Print concise C2/C4 summary for N=2^20
    print("\n=== Proved Johnson Soundness Summary (N = 2^20, m = 4) ===")
    print(f"{'rho':>6} {'delta_J':>8} {'BCIKS_F128':>11} {'BCIKS_F256':>11} {'2863_F256*':>11} {'q_ROM128':>9} {'q_QROM256':>10}")
    for row in tables["parameter_sweep"]:
        if row["N_witness"] == (1 << 20):
            print(f"1/{row['inv_rho']:<4} {row['delta_johnson_m4']:>8.4f} "
                  f"{row['bciks20_johnson_bits_F2_128']:>10.1f}b "
                  f"{row['bciks20_johnson_bits_F2_256']:>10.1f}b "
                  f"{row['affine2863_johnson_bits_F2_256_conservC20']:>10.1f}b "
                  f"{row['queries_johnson_ROM128_noPoW']:>9d} "
                  f"{row['queries_johnson_QROM256rbr_noPoW']:>10d}")


if __name__ == "__main__":
    main()
