/-
  Track B Phase 1 — Mathlib-Free Lean 4.36.0 Proof Gate
  Module: TrackBGate.CantorStreamingNtt

  Zero Mathlib, zero sorry, zero custom axioms, zero native_decide.
  Proves exact `DFR = 0` algebraic completeness of Track B Phase 1 streaming
  Cantor Additive NTT, Cantor 2-to-1 coset folding, and Mode B WARP-IVC linear
  chunk accumulation over ANY characteristic-2 field `[IsCharTwoField K]`
  (hence all Cantor Towers `F_0 .. F_9 = GF(2^{512})`):

  1. **Additive Subspace Polynomial Coset-Invariance (`additive_vanish_coset_invariant`):**
     For any `F_2`-linear (`W (a + b) = W a + W b`) vanishing polynomial `W` that
     vanishes on the lower chunk subspace `V_b`, `W (cosetShift c + lowerPt j) = W (cosetShift c)`
     — proving why upper Cantor basis weights are constant across every coset!
  2. **Coset-Streaming vs Full-In-RAM Additive NTT Identity (`cantor_coset_streaming_eq_full_eval`):**
     Proves that streaming the witness in `U` sequential blocks of size `B` into a
     single `B`-element RAM accumulator buffer (`streamFoldUpper`) followed by a local
     size-`B` lower butterfly (`localLowerEval`) produces the EXACT bit-identical
     output of the full-in-RAM evaluation `fullNttEval` (`DFR = 0` streaming completeness).
  3. **Cantor Additive-RS 2-to-1 Coset Folding Identity (`cantor_rs_two_to_one_fold_identity`):**
     For any coset pair `(x, x + v)` with `v ≠ 0` and quotient map `q(x) = x * (x + v)`:
     proves `q(x + v) = q(x)` and exact recovery of `f_odd(q(x))`, `f_even(q(x))`,
     and `f_even(q(x)) + α * f_odd(q(x))` for ALL folding challenges `α : K`.
  4. **Mode B Linear Chunk-Accumulated WARP-IVC Folding Identity (`warp_ivc_chunk_linearity`):**
     Proves exact linearity of chunk folding `Acc' = Acc + γ * Cur` under NTT evaluation.
-/

import TrackBGate.CantorTower
import TrackBGate.ZkBlinding

namespace TrackBGate.CantorStreamingNtt

open TrackBGate.CantorTower

section StreamingNttAlgebra

variable {K : Type u} [IsCharTwoField K]

/-! ## 1. Double Finite Sums & Commutation (`Fubini` over Any `IsCharTwoField K`) -/

/-- Exact finite-sum commutation: `∑_u ∑_l M u l = ∑_l ∑_u M u l`. -/
theorem finSum_comm {U B : Nat} (M : Fin U → Fin B → K) :
    finSum (fun u => finSum (fun l => M u l)) =
    finSum (fun l => finSum (fun u => M u l)) := by
  induction U with
  | zero =>
      simp only [finSum]
      symm
      exact TrackBGate.ZkBlinding.finSum_zero_fn
  | succ k ih =>
      simp only [finSum]
      rw [ih (fun u l => M u.succ l), ← finSum_add]

/-! ## 2. Additive Subspace Polynomial Coset-Invariance -/

/-- An `F_2`-linear (additive) map `W : K → K` satisfies `W (a + b) = W a + W b`. -/
def IsAdditiveMap (W : K → K) : Prop :=
  ∀ a b : K, W (a + b) = W a + W b

/-- If an additive subspace polynomial `W` vanishes on a lower subspace vector `lo`,
    then `W` is constant on the entire coset `shift + lo`: `W (shift + lo) = W shift`. -/
theorem additive_vanish_coset_invariant
    (W : K → K) (hAdd : IsAdditiveMap W) (shift lo : K) (hVan : W lo = 0) :
    W (shift + lo) = W shift := by
  rw [hAdd shift lo, hVan, IsField.add_zero]

/-! ## 3. Coset-Streaming vs Full-In-RAM Cantor Additive NTT Exact Identity -/

/-- Full in-RAM evaluation of a 2D-decomposed Cantor novel-basis polynomial
    `P(x) = ∑_{u < U} ∑_{l < B} coeffs(u, l) * W_up(u, x) * W_lo(l, x)`
    at point `x = cosetShift c + lowerPt j`. -/
def fullNttEval {U B : Nat}
    (coeffs : Fin U → Fin B → K)
    (W_up : Fin U → K → K)
    (W_lo : Fin B → K → K)
    (cosetShift lowerPt : K) : K :=
  finSum (fun u : Fin U =>
    finSum (fun l : Fin B =>
      coeffs u l * (W_up u (cosetShift + lowerPt) * W_lo l (cosetShift + lowerPt))))

/-- Streaming Phase 1 (O(B) RAM): sequentially accumulates the `U` witness blocks
    into a `B`-element RAM buffer weighted by the coset-constant upper evaluations
    `W_up u cosetShift`. -/
def streamFoldUpper {U B : Nat}
    (coeffs : Fin U → Fin B → K)
    (W_up : Fin U → K → K)
    (cosetShift : K) (l : Fin B) : K :=
  finSum (fun u : Fin U => W_up u cosetShift * coeffs u l)

/-- Streaming Phase 2 (purely local size-`B` lower butterfly inside the `B`-element RAM buffer). -/
def localLowerEval {B : Nat}
    (buf : Fin B → K)
    (W_lo : Fin B → K → K)
    (pt : K) : K :=
  finSum (fun l : Fin B => buf l * W_lo l pt)

/-- **Main Theorem (`DFR = 0` Streaming NTT Completeness):**
    Whenever each upper Cantor basis polynomial `W_up u` is additive and vanishes on
    the lower chunk subspace (`W_up u lowerPt = 0`), the `O(B)`-RAM coset-streaming
    Cantor Additive NTT produces the EXACT identical field element as the full `O(N)`-RAM
    NTT evaluation at every coset point `cosetShift + lowerPt`! -/
theorem cantor_coset_streaming_eq_full_eval
    {U B : Nat}
    (coeffs : Fin U → Fin B → K)
    (W_up : Fin U → K → K)
    (W_lo : Fin B → K → K)
    (cosetShift lowerPt : K)
    (hAdd : ∀ u : Fin U, IsAdditiveMap (W_up u))
    (hVan : ∀ u : Fin U, W_up u lowerPt = 0) :
    localLowerEval (streamFoldUpper coeffs W_up cosetShift) W_lo (cosetShift + lowerPt) =
    fullNttEval coeffs W_up W_lo cosetShift lowerPt := by
  unfold localLowerEval streamFoldUpper fullNttEval
  have hL :
      finSum (fun l : Fin B =>
        finSum (fun u : Fin U => W_up u cosetShift * coeffs u l) *
          W_lo l (cosetShift + lowerPt)) =
      finSum (fun l : Fin B =>
        finSum (fun u : Fin U =>
          (W_up u cosetShift * coeffs u l) * W_lo l (cosetShift + lowerPt))) := by
    apply finSum_congr
    intro l
    rw [← TrackBGate.ZkBlinding.finSum_mul_right]
  rw [hL, finSum_comm]
  apply finSum_congr
  intro u
  apply finSum_congr
  intro l
  have hInv : W_up u (cosetShift + lowerPt) = W_up u cosetShift :=
    additive_vanish_coset_invariant (W_up u) (hAdd u) cosetShift lowerPt (hVan u)
  rw [hInv, IsField.mul_comm (W_up u cosetShift) (coeffs u l), IsField.mul_assoc]

/-! ## 4. Exact Cantor Additive-RS 2-to-1 Coset Folding Identity -/

/-- Exact quotient subspace map `q_v(x) = x * (x + v)`. -/
def cantorQuotMap (v x : K) : K :=
  x * (x + v)

/-- The quotient map `q_v(x) = x * (x + v)` is strictly invariant on every coset `{x, x + v}`. -/
theorem cantorQuotMap_coset_eq (v x : K) :
    cantorQuotMap v (x + v) = cantorQuotMap v x := by
  unfold cantorQuotMap
  rw [add_cancel_right_char2, IsField.mul_comm]

/-- **Main Theorem (`DFR = 0` Cantor 2-to-1 Additive-RS Folding):**
    Given coset evaluations `y0 = f_even + x * f_odd` and `y1 = f_even + (x + v) * f_odd`
    with `v ≠ 0`, the Cantor folding formulas
      `odd_rec  = (y0 + y1) * v⁻¹`
      `even_rec = y0 + x * odd_rec`
      `folded   = even_rec + α * odd_rec`
    recover `f_odd`, `f_even`, and `f_even + α * f_odd` EXACTLY for ALL `x, v ≠ 0, α : K`! -/
theorem cantor_rs_two_to_one_fold_identity
    (x v f_even f_odd alpha : K) (hv : v ≠ 0) :
    let y0 := f_even + x * f_odd
    let y1 := f_even + (x + v) * f_odd
    let odd_rec := (y0 + y1) * v⁻¹
    let even_rec := y0 + x * odd_rec
    odd_rec = f_odd ∧
    even_rec = f_even ∧
    even_rec + alpha * odd_rec = f_even + alpha * f_odd := by
  dsimp only
  have hy : (f_even + x * f_odd) + (f_even + (x + v) * f_odd) = v * f_odd := by
    rw [add_four_swap, IsCharTwoField.char_two, IsField.zero_add,
        ← IsField.right_distrib, add_cancel_left_char2]
  have hOdd : ((f_even + x * f_odd) + (f_even + (x + v) * f_odd)) * v⁻¹ = f_odd := by
    rw [hy, IsField.mul_comm v f_odd, IsField.mul_assoc,
        IsField.mul_inv_cancel v hv, IsField.mul_one]
  have hEven : (f_even + x * f_odd) + x * (((f_even + x * f_odd) + (f_even + (x + v) * f_odd)) * v⁻¹) =
               f_even := by
    rw [hOdd, add_cancel_right_char2]
  refine ⟨hOdd, hEven, ?_⟩
  rw [hEven, hOdd]

/-! ## 5. Mode B Chunk-Accumulated WARP-IVC Linear Folding Identity -/

/-- **Main Theorem (`DFR = 0` WARP-IVC Linear Chunk Accumulation):**
    Linearly folding a new witness chunk `cur` into the running accumulator `acc` via
    `acc'(l) = acc(l) + γ * cur(l)` commutes exactly with evaluation against any linear
    basis `W_lo` at every evaluation point `pt : K`. -/
theorem warp_ivc_chunk_linearity
    {B : Nat} (acc cur : Fin B → K) (W_lo : Fin B → K → K) (gamma pt : K) :
    localLowerEval (fun l => acc l + gamma * cur l) W_lo pt =
    localLowerEval acc W_lo pt + gamma * localLowerEval cur W_lo pt := by
  unfold localLowerEval
  have h1 :
      finSum (fun l : Fin B => (acc l + gamma * cur l) * W_lo l pt) =
      finSum (fun l : Fin B => acc l * W_lo l pt + gamma * (cur l * W_lo l pt)) := by
    apply finSum_congr
    intro l
    rw [IsField.right_distrib, IsField.mul_assoc]
  rw [h1, finSum_add, TrackBGate.ZkBlinding.finSum_mul_left]

end StreamingNttAlgebra

end TrackBGate.CantorStreamingNtt
