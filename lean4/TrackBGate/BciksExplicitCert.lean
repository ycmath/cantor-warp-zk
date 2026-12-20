/-
  Track B Phase 1 — Mathlib-Free Lean 4.36.0 Proof Gate
  Module: TrackBGate.BciksExplicitCert

  Zero Mathlib, zero sorry, zero custom axioms, zero native_decide.
  Certifies exact, ZERO-asymptotic-constant BCIKS20 Theorem 1.4 / 6.1 Johnson
  proximity-gap parameter inequalities for Track B Phase 1 production regimes:
    - Tower 7 (`GF(2^{128})`): formally proved INSUFFICIENT even for ROM-128
      at `N = 2^{20}, ρ = 1/32, m = 4` (`ε_BCIKS > 2^{-57} >> 2^{-128}`).
    - Tower 8 (`GF(2^{256})`): formally certified for `ROM-128` (`ε ≤ 2^{-184} ≤ 2^{-128}`)
      and `QROM-85-BAL` (`ε ≤ 2^{-184} ≤ 2^{-175}`), and formally proved INSUFFICIENT
      for single-rep `QROM-128` (`ε > 2^{-185} >> 2^{-260}`).
    - Tower 9 (`GF(2^{512})`): formally certified for single-rep `QROM-128`
      (`ε ≤ 2^{-440} << 2^{-260}` at `N = 2^{20}` and `ε ≤ 2^{-432} << 2^{-260}` at `N = 2^{24}`),
      including full QROM-BCS (`2025/2166`) quadratic state-restoration soundness
      `16 * (2^{128} + 1)^2 * (4 * ε) < 1`.
    - Exact integer Johnson radius & query-soundness certification for `ρ = 1/32, m = 4`:
      `1 - δ_J = 9 / (32 * √2) < 199 / 1000 < 1 / 5`, certifying exact query counts
      without floating-point or asymptotic hand-waving.
-/

import TrackBGate.WarpAndQromBcs

namespace TrackBGate.BciksExplicitCert

open TrackBGate.WarpAndQromBcs

/-! ## 1. Exact Squared BCIKS20 Johnson Formula (Zero Floating Point / Zero `O(.)`)

For `m = 4` (`m + 1/2 = 9/2`), `ρ = 2^{-r}`, `n = 2^{log_n}`, and field size `|F| = 2^B`:
  `ε_BCIKS = ((m + 1/2)^7 / (3 * ρ^{3/2})) * (n^2 / |F|)`
           `= (9^7 / (3 * 2^7)) * 2^{3r/2} * 2^{2*log_n} / 2^B`.
Squaring both strictly positive sides eliminates `√2` with ZERO precision loss:
  `ε_BCIKS^2 = 9^{13} * 2^{3*r + 4*log_n} / 2^{14 + 2*B}`.
Thus `ε_BCIKS ≤ 2^{-T}` holds if and only if:
  `9^{13} * 2^{3*r + 4*log_n + 2*T} ≤ 2^{14 + 2*B}`,
and conversely `ε_BCIKS > 2^{-T}` holds if and only if:
  `2^{14 + 2*B} < 9^{13} * 2^{3*r + 4*log_n + 2*T}`.
-/

/-- Exact `NNRat` representation of `ε_BCIKS(log_n, r, B, m=4)^2`. -/
def bciksM4SqErr (log_n r B : Nat) : NNRat :=
  ⟨9 ^ 13 * 2 ^ (3 * r + 4 * log_n), 2 ^ (14 + 2 * B), Nat.pow_pos (by decide : 0 < 2)⟩

/-- Exact `NNRat` representation of `(2^{-T})^2 = 1 / 2^{2*T}`. -/
def targetSqErr (T : Nat) : NNRat :=
  ⟨1, 2 ^ (2 * T), Nat.pow_pos (by decide : 0 < 2)⟩

/-- Exact integer bound `2^41 < 9^13 < 2^42` (proved by kernel arithmetic). -/
theorem nine_pow_13_lt_two_pow_42 : 9 ^ 13 < 2 ^ 42 := by decide

theorem two_pow_41_lt_nine_pow_13 : 2 ^ 41 < 9 ^ 13 := by decide

/-- General sufficient condition: if `42 + 3*r + 4*log_n + 2*T ≤ 14 + 2*B`,
    then `bciksM4SqErr log_n r B ≤ targetSqErr T` (i.e. `ε_BCIKS ≤ 2^{-T}`). -/
theorem bciks_m4_cert_of_exponent_le
    (log_n r B T : Nat)
    (hExp : 42 + 3 * r + 4 * log_n + 2 * T ≤ 14 + 2 * B) :
    bciksM4SqErr log_n r B ≤ targetSqErr T := by
  change (9 ^ 13 * 2 ^ (3 * r + 4 * log_n)) * 2 ^ (2 * T) ≤ 1 * 2 ^ (14 + 2 * B)
  rw [Nat.one_mul, Nat.mul_assoc, ← Nat.pow_add]
  have h1 : 9 ^ 13 ≤ 2 ^ 42 := Nat.le_of_lt nine_pow_13_lt_two_pow_42
  have h2 : 9 ^ 13 * 2 ^ (3 * r + 4 * log_n + 2 * T) ≤
            2 ^ 42 * 2 ^ (3 * r + 4 * log_n + 2 * T) :=
    Nat.mul_le_mul_right _ h1
  rw [← Nat.pow_add] at h2
  have h3 : 2 ^ (42 + (3 * r + 4 * log_n + 2 * T)) ≤ 2 ^ (14 + 2 * B) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    omega
  exact Nat.le_trans h2 h3

/-- General impossibility criterion: if `14 + 2*B ≤ 41 + 3*r + 4*log_n + 2*T`,
    then `targetSqErr T < bciksM4SqErr log_n r B` (i.e. `ε_BCIKS > 2^{-T}`). -/
theorem bciks_m4_fails_of_exponent_ge
    (log_n r B T : Nat)
    (hExp : 14 + 2 * B ≤ 41 + 3 * r + 4 * log_n + 2 * T) :
    targetSqErr T < bciksM4SqErr log_n r B := by
  change 1 * 2 ^ (14 + 2 * B) < (9 ^ 13 * 2 ^ (3 * r + 4 * log_n)) * 2 ^ (2 * T)
  rw [Nat.one_mul, Nat.mul_assoc, ← Nat.pow_add]
  have hpowPos : 0 < 2 ^ (3 * r + 4 * log_n + 2 * T) := Nat.pow_pos (by decide : 0 < 2)
  have h1 : 2 ^ (14 + 2 * B) ≤ 2 ^ (41 + (3 * r + 4 * log_n + 2 * T)) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    omega
  rw [Nat.pow_add 2 41 (3 * r + 4 * log_n + 2 * T)] at h1
  have h2 : 2 ^ 41 * 2 ^ (3 * r + 4 * log_n + 2 * T) <
            9 ^ 13 * 2 ^ (3 * r + 4 * log_n + 2 * T) :=
    Nat.mul_lt_mul_of_pos_right two_pow_41_lt_nine_pow_13 hpowPos
  exact Nat.lt_of_le_of_lt h1 h2

/-! ## 2. Concrete Track B Phase 1 Field-Size Certifications (`ρ = 1/32, m = 4`) -/

/-- Tower 7 (`GF(2^{128})`) FAILS `ROM-128` at `N = 2^{20}, ρ = 1/32` (`log_n = 25`):
    `ε_BCIKS > 2^{-57}` (more than `2^{71}×` weaker than `2^{-128}`). -/
theorem tower7_bciks_fails_rom128 :
    targetSqErr 57 < bciksM4SqErr 25 5 128 :=
  bciks_m4_fails_of_exponent_ge 25 5 128 57 (by omega)

/-- Tower 8 (`GF(2^{256})`) PASSES `ROM-128` and `QROM-85-BAL` at `N = 2^{20}, ρ = 1/32`:
    exact single-rep BCIKS20 error satisfies `ε_BCIKS ≤ 2^{-184}`. -/
theorem tower8_bciks_cert_184b_N20 :
    bciksM4SqErr 25 5 256 ≤ targetSqErr 184 :=
  bciks_m4_cert_of_exponent_le 25 5 256 184 (by omega)

/-- Tower 8 (`GF(2^{256})`) also PASSES `ROM-128` and `QROM-85-BAL` at `N = 2^{24}, ρ = 1/32`:
    exact single-rep BCIKS20 error satisfies `ε_BCIKS ≤ 2^{-176} < 2^{-175}`. -/
theorem tower8_bciks_cert_176b_N24 :
    bciksM4SqErr 29 5 256 ≤ targetSqErr 176 :=
  bciks_m4_cert_of_exponent_le 29 5 256 176 (by omega)

/-- Tower 8 (`GF(2^{256})`) FAILS single-rep `QROM-128` (`260` RBR bits needed):
    at `N = 2^{20}, ρ = 1/32`, `ε_BCIKS > 2^{-185} >> 2^{-260}`, formally justifying
    the mandatory upgrade to 1-rep Tower 9 (`GF(2^{512})`). -/
theorem tower8_bciks_fails_qrom128 :
    targetSqErr 185 < bciksM4SqErr 25 5 256 :=
  bciks_m4_fails_of_exponent_ge 25 5 256 185 (by omega)

/-- Tower 9 (`GF(2^{512})`) PASSES single-rep `QROM-128` at `N = 2^{20}, ρ = 1/32`
    with `180` bits of headroom above `260`: `ε_BCIKS ≤ 2^{-440}`. -/
theorem tower9_bciks_cert_440b_N20 :
    bciksM4SqErr 25 5 512 ≤ targetSqErr 440 :=
  bciks_m4_cert_of_exponent_le 25 5 512 440 (by omega)

/-- Tower 9 (`GF(2^{512})`) PASSES single-rep `QROM-128` even at `N = 2^{24}, ρ = 1/32`:
    `ε_BCIKS ≤ 2^{-432} << 2^{-260}`. -/
theorem tower9_bciks_cert_432b_N24 :
    bciksM4SqErr 29 5 512 ≤ targetSqErr 432 :=
  bciks_m4_cert_of_exponent_le 29 5 512 432 (by omega)

/-- Parametric QROM-BCS (`2025/2166`) quadratic state-restoration margin lemma:
    for `Q = 2^{qBits}`, `c_qrom = 2^{cBits}`, `R = 2^{rBits}` rounds, and per-round
    error `2^{-errBits}`, if `cBits + 2*(qBits+1) + rBits + marginBits < errBits`, then
    `c_qrom * (Q + 1)^2 * (R * 2^{-errBits}) < 2^{-marginBits}`. -/
theorem qrom_folding_error_bound
    (qBits rBits cBits marginBits errBits : Nat)
    (hExp : cBits + 2 * (qBits + 1) + rBits + marginBits < errBits) :
    (2 ^ cBits * (2 ^ qBits + 1) ^ 2 * 2 ^ rBits) * 2 ^ marginBits < 2 ^ errBits := by
  have h1 : 2 ^ qBits + 1 ≤ 2 ^ (qBits + 1) := by
    have hpos : 1 ≤ 2 ^ qBits := Nat.pow_pos (by decide : 0 < 2)
    have hdbl : 2 ^ (qBits + 1) = 2 ^ qBits * 2 := Nat.pow_succ 2 qBits
    omega
  have h2 : (2 ^ qBits + 1) ^ 2 ≤ (2 ^ (qBits + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (2 ^ (qBits + 1)) ^ 2 = 2 ^ ((qBits + 1) * 2) := (Nat.pow_mul 2 (qBits + 1) 2).symm
  rw [h3] at h2
  have h4 : 2 ^ cBits * (2 ^ qBits + 1) ^ 2 * 2 ^ rBits ≤
            2 ^ cBits * 2 ^ ((qBits + 1) * 2) * 2 ^ rBits :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
  have h5 : (2 ^ cBits * (2 ^ qBits + 1) ^ 2 * 2 ^ rBits) * 2 ^ marginBits ≤
            (2 ^ cBits * 2 ^ ((qBits + 1) * 2) * 2 ^ rBits) * 2 ^ marginBits :=
    Nat.mul_le_mul_right _ h4
  have h6 : (2 ^ cBits * 2 ^ ((qBits + 1) * 2) * 2 ^ rBits) * 2 ^ marginBits =
            2 ^ (cBits + (qBits + 1) * 2 + rBits + marginBits) := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  rw [h6] at h5
  have h7 : 2 ^ (cBits + (qBits + 1) * 2 + rBits + marginBits) < 2 ^ errBits :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  exact Nat.lt_of_le_of_lt h5 h7

/-- Full QROM-BCS (`2025/2166`) quadratic state-restoration margin for Tower 9 (`N = 2^{24}`):
    for `Q = 2^{128}`, `c_qrom = 16`, and `R = 4` WHIR rounds,
    `c_qrom * (Q + 1)^2 * (R * 2^{-432}) < 2^{-160}`. -/
theorem tower9_qrom128_folding_error_negligible :
    (16 * (2 ^ 128 + 1) ^ 2 * 4) * 2 ^ 160 < 2 ^ 432 := by
  have h := qrom_folding_error_bound 128 2 4 160 432 (by omega)
  exact h

/-! ## 3. Exact Integer Johnson Query-Radius Certification (`ρ = 1/32, m = 4`)

For `ρ = 1/32` and `m = 4`:
  `1 - δ_J = (1 + 1/(2m)) * √ρ = (9/8) * (1 / (4 * √2)) = 9 / (32 * √2)`.
Exact squared rational check:
  `(9 / (32 * √2))^2 = 81 / 2048 < (199 / 1000)^2 = 39601 / 1000000 < (1 / 5)^2 = 1 / 25`.
Therefore `δ_J > 801 / 1000 > 4 / 5`, so every single query rejects with probability
`> 80.1%`, i.e., false acceptance per query is `< 199 / 1000 < 1 / 5`!
-/

theorem johnson_m4_rho32_one_sub_lt_199_1000 :
    81 * 1000 ^ 2 < 199 ^ 2 * 2048 := by decide

theorem johnson_m4_rho32_one_sub_lt_one_fifth :
    81 * 25 < 2048 := by decide

/-- Exact `NNRat` certification: `(199 / 1000)^55 ≤ 2^{-128}` (`ROM-128` w=0 query bound: `q = 55`). -/
theorem rom128_w0_q55_query_cert :
    NNRat.pow ⟨199, 1000, by decide⟩ 55 ≤ ⟨1, 2 ^ 128, Nat.pow_pos (by decide : 0 < 2)⟩ := by
  have h : 199 ^ 55 * 2 ^ 128 ≤ 1000 ^ 55 := by decide
  have hnum : (NNRat.pow ⟨199, 1000, by decide⟩ 55).num = 199 ^ 55 := by rfl
  have hden : (NNRat.pow ⟨199, 1000, by decide⟩ 55).den = 1000 ^ 55 := by rfl
  change (NNRat.pow ⟨199, 1000, by decide⟩ 55).num * 2 ^ 128 ≤
         1 * (NNRat.pow ⟨199, 1000, by decide⟩ 55).den
  rw [hnum, hden, Nat.one_mul]
  exact h

/-- Exact `NNRat` certification: `(199 / 1000)^47 ≤ 2^{-108}` (`ROM-128` w=20 PoW query bound: `q = 47`). -/
theorem rom128_w20_q47_query_cert :
    NNRat.pow ⟨199, 1000, by decide⟩ 47 ≤ ⟨1, 2 ^ 108, Nat.pow_pos (by decide : 0 < 2)⟩ := by
  have h : 199 ^ 47 * 2 ^ 108 ≤ 1000 ^ 47 := by decide
  have hnum : (NNRat.pow ⟨199, 1000, by decide⟩ 47).num = 199 ^ 47 := by rfl
  have hden : (NNRat.pow ⟨199, 1000, by decide⟩ 47).den = 1000 ^ 47 := by rfl
  change (NNRat.pow ⟨199, 1000, by decide⟩ 47).num * 2 ^ 108 ≤
         1 * (NNRat.pow ⟨199, 1000, by decide⟩ 47).den
  rw [hnum, hden, Nat.one_mul]
  exact h

/-- Exact `NNRat` certification: `(199 / 1000)^105 ≤ 2^{-244}` (`QROM-128` Round-0 with `w_0 = 18` PoW
    and `+2` R-round union bound: `260 + 2 - 18 = 244` RBR bits at `q_0 = 105`!). -/
theorem qrom128_r0_q105_query_cert :
    NNRat.pow ⟨199, 1000, by decide⟩ 105 ≤ ⟨1, 2 ^ 244, Nat.pow_pos (by decide : 0 < 2)⟩ := by
  have h : 199 ^ 105 * 2 ^ 244 ≤ 1000 ^ 105 := by decide
  have hnum : (NNRat.pow ⟨199, 1000, by decide⟩ 105).num = 199 ^ 105 := by rfl
  have hden : (NNRat.pow ⟨199, 1000, by decide⟩ 105).den = 1000 ^ 105 := by rfl
  change (NNRat.pow ⟨199, 1000, by decide⟩ 105).num * 2 ^ 244 ≤
         1 * (NNRat.pow ⟨199, 1000, by decide⟩ 105).den
  rw [hnum, hden, Nat.one_mul]
  exact h

end TrackBGate.BciksExplicitCert
