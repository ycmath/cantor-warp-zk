/-
  Track B Phase 1 — Mathlib-Free Lean 4.36.0 Proof Gate
  Module: TrackBGate.ZkBlinding

  Zero Mathlib, zero sorry, zero custom axioms, zero native_decide.
  Proves exact `DFR = 0` completeness and perfect information-theoretic hiding
  for Zero-Knowledge blinding over arbitrary characteristic-2 fields
  (`[IsCharTwoField K]`, hence all Cantor Towers `F_0 .. F_9 = GF(2^{512})`):

  1. **Vanishing-Subspace Polynomial Blinding (`f_blind(x) = f(x) + Z_H(x) * r(x)`):**
     - `vanishing_blind_eval_eq`: exact witness-domain preservation (`Z_H x = 0 → f_blind x = f x`).
     - `vanishing_blind_sum_preserved`: exact sumcheck inner-product preservation on `H` (`DFR = 0`).
     - `vanishing_blind_off_domain_bijection`: at any off-domain Merkle query point `x`
       with `Z_H x ≠ 0`, the blinding map `r ↦ f x + Z_H x * r` is an exact bijection
       `K → K` (injective + surjective with explicit inverse), certifying perfect hiding
       of off-domain codeword evaluations!
  2. **Additive Witness-Mask Blinding & Characteristic-2 Zero-Sum Masks:**
     - `masked_inner_prod_decomp`: `⟨w + b, eq⟩ = ⟨w, eq⟩ + ⟨b, eq⟩` (sumcheck linearity).
     - `additive_blind_involutive`, `additive_blind_bijection`: `b ↦ w + b` is a self-inverse
       bijection on `Fin N → K` (perfect one-time-pad witness hiding).
     - `mkZeroSumMask` & `finSum_mkZeroSumMask`: explicit char-2 zero-sum blinding vector
       constructor with `finSum (mkZeroSumMask r) = 0` for all `r : Fin n → K`,
       proving `zero_sum_mask_preserves_sum`: `finSum (w + mkZeroSumMask r) = finSum w`.
-/

import TrackBGate.CantorTower

namespace TrackBGate.ZkBlinding

open TrackBGate.CantorTower

section CharTwoZkBlinding

variable {K : Type u} [IsCharTwoField K]

/-! ## 1. Finite Sum Linearity Helpers (Self-Contained) -/

theorem finSum_zero_fn : ∀ {n : Nat}, finSum (fun _ : Fin n => (0 : K)) = 0
  | 0 => rfl
  | _ + 1 => by
      simp only [finSum, finSum_zero_fn, IsField.zero_add]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [finSum]
      rw [h ⟨0, Nat.zero_lt_succ k⟩, ih (fun j => h j.succ)]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero =>
      simp only [finSum, IsField.zero_add]
  | succ k ih =>
      simp only [finSum]
      rw [ih (fun j => f j.succ) (fun j => g j.succ)]
      exact add_four_swap _ _ _ _

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero =>
      simp only [finSum, mul_zero]
  | succ k ih =>
      simp only [finSum]
      rw [ih (fun j => f j.succ), IsField.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero =>
      simp only [finSum, zero_mul]
  | succ k ih =>
      simp only [finSum]
      rw [ih (fun j => f j.succ), IsField.right_distrib]

/-! ## 2. Vanishing-Subspace Blinding (`f_blind(x) = f(x) + Z_H(x) * r(x)`) -/

/-- Exact pointwise evaluation of a vanishing-subspace blinded polynomial. -/
def vanishBlindEval (f Z_H r : α → K) (x : α) : K :=
  f x + Z_H x * r x

/-- On the witness domain `H` where `Z_H x = 0`, blinding is an exact identity (`DFR = 0`). -/
theorem vanishing_blind_eval_eq (f Z_H r : α → K) (x : α) (hZ : Z_H x = 0) :
    vanishBlindEval f Z_H r x = f x := by
  unfold vanishBlindEval
  rw [hZ, zero_mul, IsField.add_zero]

/-- Exact sumcheck inner-product preservation on `H`: for any weighting function `eq`,
    `∑_{i ∈ H} f_blind(i) * eq(i) = ∑_{i ∈ H} f(i) * eq(i)`. -/
theorem vanishing_blind_sum_preserved
    {N : Nat} (f Z_H r eq : Fin N → K)
    (hZ : ∀ i : Fin N, Z_H i = 0) :
    finSum (fun i => vanishBlindEval f Z_H r i * eq i) =
    finSum (fun i => f i * eq i) := by
  apply finSum_congr
  intro i
  rw [vanishing_blind_eval_eq f Z_H r i (hZ i)]

/-- Off-domain hiding bijection: at any Merkle query point `x` outside `H` (`Z_H x ≠ 0`),
    the map `rVal ↦ fVal + zVal * rVal` is an exact bijection `K → K` with explicit inverse
    `y ↦ zVal⁻¹ * (y + fVal)` — certifying perfect information-theoretic hiding! -/
theorem vanishing_blind_off_domain_bijection
    (fVal zVal : K) (hz : zVal ≠ 0) :
    (∀ r1 r2 : K, fVal + zVal * r1 = fVal + zVal * r2 → r1 = r2) ∧
    (∀ y : K, ∃ r : K, fVal + zVal * r = y) := by
  constructor
  · intro r1 r2 h
    have h1 : zVal * r1 = zVal * r2 := add_left_cancel h
    have h2 : zVal⁻¹ * (zVal * r1) = zVal⁻¹ * (zVal * r2) := congrArg (fun t => zVal⁻¹ * t) h1
    rw [← IsField.mul_assoc, ← IsField.mul_assoc, inv_mul_cancel hz,
        IsField.one_mul, IsField.one_mul] at h2
    exact h2
  · intro y
    refine ⟨zVal⁻¹ * (y + fVal), ?_⟩
    rw [← IsField.mul_assoc, IsField.mul_inv_cancel zVal hz, IsField.one_mul,
        IsField.add_comm y fVal, add_cancel_left_char2]

/-! ## 3. Additive Witness Masking & Characteristic-2 Zero-Sum Blinding -/

/-- Inner product `⟨u, v⟩ = ∑_{i=0}^{N-1} u(i) * v(i)`. -/
def innerProd {N : Nat} (u v : Fin N → K) : K :=
  finSum (fun i => u i * v i)

/-- Linear homomorphic sumcheck blinding identity: `⟨w + b, eq⟩ = ⟨w, eq⟩ + ⟨b, eq⟩`. -/
theorem masked_inner_prod_decomp {N : Nat} (w b eq : Fin N → K) :
    innerProd (fun i => w i + b i) eq = innerProd w eq + innerProd b eq := by
  unfold innerProd
  have h1 : finSum (fun i => (w i + b i) * eq i) =
            finSum (fun i => w i * eq i + b i * eq i) :=
    finSum_congr (fun i => IsField.right_distrib (w i) (b i) (eq i))
  rw [h1, finSum_add]

/-- Characteristic-2 additive blinding map `b ↦ (i ↦ w i + b i)` is self-inverse (involutive). -/
theorem additive_blind_involutive {N : Nat} (w b : Fin N → K) :
    (fun i => w i + (w i + b i)) = b := by
  funext i
  exact add_cancel_left_char2 (w i) (b i)

/-- Perfect one-time-pad witness hiding: for any fixed witness `w`, the masking map
    `b ↦ w + b` is a bijection `(Fin N → K) → (Fin N → K)`. -/
theorem additive_blind_bijection {N : Nat} (w : Fin N → K) :
    (∀ b1 b2 : Fin N → K, (fun i => w i + b1 i) = (fun i => w i + b2 i) → b1 = b2) ∧
    (∀ y : Fin N → K, ∃ b : Fin N → K, (fun i => w i + b i) = y) := by
  constructor
  · intro b1 b2 h
    funext i
    have hi : w i + b1 i = w i + b2 i := congrFun h i
    exact add_left_cancel hi
  · intro y
    refine ⟨fun i => w i + y i, ?_⟩
    exact additive_blind_involutive w y

/-- Explicit characteristic-2 zero-sum blinding vector of length `n + 1`:
    sets entry `0` to the sum of the `n` free random entries `r 0, ..., r (n-1)`. -/
def mkZeroSumMask {n : Nat} (r : Fin n → K) : Fin (n + 1) → K :=
  Fin.cases (finSum r) r

/-- The explicit char-2 zero-sum blinding vector sums to `0` for ALL `r : Fin n → K`. -/
theorem finSum_mkZeroSumMask {n : Nat} (r : Fin n → K) :
    finSum (mkZeroSumMask r) = 0 := by
  simp only [finSum, mkZeroSumMask]
  have h0 : Fin.cases (finSum r) r ⟨0, Nat.zero_lt_succ n⟩ = finSum r := rfl
  have hs : (fun j : Fin n => Fin.cases (finSum r) r j.succ) = r := by
    funext j
    rfl
  rw [h0, hs, IsCharTwoField.char_two]

/-- Adding `mkZeroSumMask r` to any witness `w` preserves its exact sum (`DFR = 0`). -/
theorem zero_sum_mask_preserves_sum {n : Nat} (w : Fin (n + 1) → K) (r : Fin n → K) :
    finSum (fun i => w i + mkZeroSumMask r i) = finSum w := by
  rw [finSum_add, finSum_mkZeroSumMask, IsField.add_zero]

end CharTwoZkBlinding

end TrackBGate.ZkBlinding
