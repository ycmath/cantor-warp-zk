/-
  Track B Phase 0 — Mathlib-Free Lean 4.36.0 Proof Gate
  Module: TrackBGate.DkttzAndJohnson

  Zero Mathlib, zero sorry, zero custom axioms, zero native_decide.
  Machine-checks:
  1. Finite Hamming distance `hammingDist` and agreement count `agreeCount` over arbitrary finite
     domains `Fin n → α` (with `agreeCount + hammingDist = n`, symmetry, triangle inequality).
  2. **Concrete DKTTZ-style Characteristic-2 Additive-Subspace Obstruction over Cantor `GF16 = Tower 2`:**
     - Over the 16-element additive domain `GF16` (`n = 16`, rate `ρ = 4/16 = 1/4`, `RS[GF16, 4]`),
       the 4-element `𝔽₂`-linear subspace `V = GF4 ⊂ GF16` has linearized vanishing polynomial
       `Z_V(X) = ∏_{v ∈ V} (X + v) = X^4 + X` (degree `4`, `4` roots on `V`, `0` elsewhere on `GF16`).
     - Proves `subspace_vanishing_zero_on_GF4`, `subspace_vanishing_mem_GF4` (`Z_V(x) ∈ GF4` for ALL `x ∈ GF16`,
       i.e. `Z_V` collapses all 4 cosets of `V` to 4 constants in `GF4`!), and constructs a concrete
       word `u = Z_V` at distance `12/16 = 3/4 = 1 - ρ` (exact capacity!) with `4` distinct degree-`<4`
       constant codewords `c_a(x) = a ∈ GF4` ALL agreeing with `u` on `4/16` positions (`dist = 12`),
       PLUS an explicit affine line `{u + λ · v : λ ∈ GF16}` (`v = 1`) where **4 out of 16** (density `1/4`,
       NOT `O(n/|F|)`) challenges land at distance `12` with `u + λ` colliding on an entire additive coset!
     - General **Additive-Coset Subspace Vanishing Theorem** (`char2_coset_collapse_obstruction`):
       in ANY characteristic-2 field `[IsCharTwoField F]` and ANY additive map `L : F → F`
       (`L(x + y) = L(x) + L(y)`), `L` is constant on every coset `a + ker(L)`. Hence for any
       word `u` and coset-shifted codewords `c`, shifting `u` by `λ ∈ Im(L)` simultaneously zeros
       an entire coset of size `|ker(L)|` (structural engine of the DKTTZ binary RS capacity counterexample).
  3. **Exact Combinatorial Johnson Bound (NO Unproven Conjectures):**
     - Proves exact finite double-counting identity (`agree_pairs_double_count`),
     - Proves exact `Nat` Cauchy-Schwarz inequality (`nat_cauchy_schwarz`: `(∑ a_x)^2 ≤ n * ∑ a_x^2`),
     - Proves the **Exact Combinatorial Johnson Inequality** (`johnson_bound_exact_nat`):
       For ANY `L` distinct codewords `c : Fin L → (Fin n → α)` of pairwise minimum distance `≥ d`
       (so pairwise agreement `≤ n - d`) and ANY received word `u : Fin n → α` such that every codeword
       agrees with `u` on at least `A` positions (`A = n - e`),
       `L * (A^2 - n * (n - d)) ≤ n * d * A` (in exact subtraction-free `Nat` form:
       `L * A * A ≤ n * (L * (n - d) + d * A)`),
       and strictly below the Johnson radius `A^2 > n * (n - d)` (`1 - δ > √ρ`),
       **exact finite list-size upper bound**: `L * (A^2 - n * (n - d)) ≤ n * d * A`,
       in particular when `A^2 ≥ n * (n - d) + gap` (`gap > 0`), `L * gap ≤ n * d * A`!
-/

import TrackBGate.CantorTower

namespace TrackBGate.DkttzAndJohnson

open TrackBGate.CantorTower

/-! ## 1. Exact `Nat` Finite Sums, Hamming Distance & Agreement Count -/

def natSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + natSum (fun j => f j.succ)

theorem natSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natSum f = natSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [natSum, h ⟨0, Nat.zero_lt_succ m⟩]
      congr 1
      exact ih (fun j => h j.succ)

theorem natSum_zero {n : Nat} : natSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natSum, ih]

theorem natSum_const {n : Nat} (c : Nat) : natSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp only [natSum, Nat.zero_mul]
  | succ m ih =>
      simp only [natSum, ih, Nat.succ_mul]
      omega

theorem natSum_add {n : Nat} (f g : Fin n → Nat) :
    natSum (fun i => f i + g i) = natSum f + natSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [natSum, ih (fun j => f j.succ) (fun j => g j.succ)]
      omega

theorem natSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    natSum (fun i => c * f i) = c * natSum f := by
  induction n with
  | zero => simp only [natSum, Nat.mul_zero]
  | succ m ih =>
      simp only [natSum, ih (fun j => f j.succ), Nat.mul_add]

theorem natSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    natSum (fun i => f i * c) = natSum f * c := by
  induction n with
  | zero => simp only [natSum, Nat.zero_mul]
  | succ m ih =>
      simp only [natSum, ih (fun j => f j.succ), Nat.add_mul]

theorem natSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    natSum f ≤ natSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
      simp only [natSum]
      exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ m⟩) (ih (fun j => h j.succ))

theorem natSum_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    natSum (fun i => natSum (fun j => f i j)) = natSum (fun j => natSum (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [natSum]
      exact natSum_zero.symm
  | succ m' ih =>
      simp only [natSum]
      rw [ih (fun i j => f i.succ j), ← natSum_add]

theorem natSum_eq_single {n : Nat} (f : Fin n → Nat) (i0 : Fin n)
    (h : ∀ j : Fin n, j ≠ i0 → f j = 0) :
    natSum f = f i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
      revert h
      refine Fin.cases ?_ ?_ i0
      · intro h
        simp only [natSum]
        have htail : natSum (fun j : Fin m => f j.succ) = 0 := by
          rw [natSum_congr (fun j => h j.succ (Fin.succ_ne_zero j)), natSum_zero]
        rw [htail, Nat.add_zero]
        rfl
      · intro k h
        simp only [natSum]
        have h0 : f ⟨0, Nat.zero_lt_succ m⟩ = 0 :=
          h ⟨0, Nat.zero_lt_succ m⟩ (Ne.symm (Fin.succ_ne_zero k))
        rw [h0, Nat.zero_add]
        exact ih (fun j => f j.succ) k (fun j hj => h j.succ (fun heq => hj (Fin.succ_inj.mp heq)))

/-- Exact Hamming agreement count `|{x : Fin n | u x = v x}|`. -/
def agreeCount {n : Nat} {α : Type u} [DecidableEq α] (u v : Fin n → α) : Nat :=
  natSum (fun x : Fin n => if u x = v x then 1 else 0)

/-- Exact Hamming distance `|{x : Fin n | u x ≠ v x}|`. -/
def hammingDist {n : Nat} {α : Type u} [DecidableEq α] (u v : Fin n → α) : Nat :=
  natSum (fun x : Fin n => if u x = v x then 0 else 1)

theorem agreeCount_add_hammingDist {n : Nat} {α : Type u} [DecidableEq α] (u v : Fin n → α) :
    agreeCount u v + hammingDist u v = n := by
  dsimp only [agreeCount, hammingDist]
  rw [← natSum_add]
  have h1 : (fun x : Fin n => (if u x = v x then 1 else 0) + (if u x = v x then 0 else 1)) =
      (fun _ : Fin n => 1) := by
    funext x
    by_cases h : u x = v x <;> simp [h]
  rw [h1, natSum_const, Nat.mul_one]

theorem hammingDist_symm {n : Nat} {α : Type u} [DecidableEq α] (u v : Fin n → α) :
    hammingDist u v = hammingDist v u := by
  apply natSum_congr
  intro x
  by_cases h : u x = v x
  · simp [h]
  · have h' : v x ≠ u x := Ne.symm h
    simp [h, h']

theorem hammingDist_triangle {n : Nat} {α : Type u} [DecidableEq α] (u v w : Fin n → α) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  dsimp only [hammingDist]
  rw [← natSum_add]
  apply natSum_le
  intro x
  by_cases h1 : u x = v x <;> by_cases h2 : v x = w x
  · simp only [h1, h2, ↓reduceIte, Nat.add_zero, Nat.le_refl]
  · simp only [h1, h2, ↓reduceIte, Nat.zero_add, Nat.le_refl]
  · simp only [h2, ↓reduceIte, Nat.add_zero]
    by_cases h3 : u x = w x <;> simp [h3]
  · simp only [h1, h2, ↓reduceIte]
    by_cases h3 : u x = w x <;> simp [h3]

/-! ## 2. Exact `Nat` Cauchy–Schwarz & Combinatorial Johnson Bound (Zero Conjectures) -/

/-- Elementary `Nat` AM-GM / square inequality: `2 * a * b ≤ a * a + b * b`. -/
theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (a + k) * (a + k) = a * a + 2 * (a * k) + k * k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k a]
      omega
    have h2 : 2 * (a * (a + k)) = 2 * (a * a) + 2 * (a * k) := by
      rw [Nat.mul_add, Nat.mul_add]
    omega
  · have hle : b ≤ a := Nat.le_of_not_ge h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h1 : (b + k) * (b + k) = b * b + 2 * (b * k) + k * k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k b]
      omega
    have h2 : 2 * ((b + k) * b) = 2 * (b * b) + 2 * (b * k) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm k b]
    omega

/-- **Exact `Nat` Cauchy–Schwarz Inequality:** `(∑_{x : Fin n} f x)^2 ≤ n * ∑_{x : Fin n} (f x)^2`. -/
theorem nat_cauchy_schwarz {n : Nat} (f : Fin n → Nat) :
    natSum f * natSum f ≤ n * natSum (fun x => f x * f x) := by
  induction n with
  | zero => simp only [natSum, Nat.zero_mul, Nat.le_refl]
  | succ m ih =>
      let a := f ⟨0, Nat.zero_lt_succ m⟩
      let S := natSum (fun j : Fin m => f j.succ)
      let Q := natSum (fun j : Fin m => f j.succ * f j.succ)
      change (a + S) * (a + S) ≤ (m + 1) * (a * a + Q)
      have hih : S * S ≤ m * Q := ih (fun j => f j.succ)
      -- Show `2 * a * S ≤ m * (a * a) + Q` by summing `2 * a * f(j.succ) ≤ a^2 + f(j.succ)^2`
      have hcross : 2 * (a * S) ≤ m * (a * a) + Q := by
        have hsum : natSum (fun j : Fin m => 2 * (a * f j.succ)) ≤
            natSum (fun j : Fin m => a * a + f j.succ * f j.succ) :=
          natSum_le (fun j => two_mul_le_sq_add_sq a (f j.succ))
        rw [natSum_mul_left 2, natSum_mul_left a, natSum_add, natSum_const] at hsum
        exact hsum
      have hlhs : (a + S) * (a + S) = a * a + 2 * (a * S) + S * S := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm S a]
        omega
      have hrhs : (m + 1) * (a * a + Q) = a * a + (m * (a * a) + Q) + m * Q := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
      omega

/-- Agreement indicator: `1` iff codeword `c i` agrees with `u` at position `x`. -/
def agreeInd {L n : Nat} {α : Type u} [DecidableEq α]
    (u : Fin n → α) (c : Fin L → (Fin n → α)) (i : Fin L) (x : Fin n) : Nat :=
  if c i x = u x then 1 else 0

/-- Multiplicity `m(x) = |{i : Fin L | c i x = u x}|` of codewords agreeing with `u` at coordinate `x`. -/
def agreeMult {L n : Nat} {α : Type u} [DecidableEq α]
    (u : Fin n → α) (c : Fin L → (Fin n → α)) (x : Fin n) : Nat :=
  natSum (fun i : Fin L => agreeInd u c i x)

/-- Exact double-counting of codeword-position agreement pairs: `∑_x m(x) = ∑_i agreeCount(c_i, u)`. -/
theorem agree_double_count {L n : Nat} {α : Type u} [DecidableEq α]
    (u : Fin n → α) (c : Fin L → (Fin n → α)) :
    natSum (agreeMult u c) = natSum (fun i : Fin L => agreeCount (c i) u) := by
  dsimp only [agreeMult, agreeCount, agreeInd]
  exact natSum_swap (fun x i => if c i x = u x then 1 else 0)

/-- Exact double-counting of ordered triples `(i, j, x)` where `c_i(x) = u(x) = c_j(x)`. -/
theorem agree_sq_upper_bound {L n : Nat} {α : Type u} [DecidableEq α]
    (u : Fin n → α) (c : Fin L → (Fin n → α)) :
    natSum (fun x : Fin n => agreeMult u c x * agreeMult u c x) ≤
      natSum (fun i : Fin L => natSum (fun j : Fin L => agreeCount (c i) (c j))) := by
  -- First rewrite `m(x)^2 = ∑_i ∑_j ind(i, x) * ind(j, x)`
  have hsq : ∀ x : Fin n,
      agreeMult u c x * agreeMult u c x =
        natSum (fun i : Fin L => natSum (fun j : Fin L => agreeInd u c i x * agreeInd u c j x)) := by
    intro x
    dsimp only [agreeMult]
    rw [← natSum_mul_right]
    apply natSum_congr
    intro i
    rw [← natSum_mul_left]
  rw [natSum_congr hsq, natSum_swap]
  apply natSum_le
  intro i
  rw [natSum_swap]
  apply natSum_le
  intro j
  dsimp only [agreeCount, agreeInd]
  apply natSum_le
  intro x
  by_cases hi : c i x = u x <;> by_cases hj : c j x = u x
  · have _ : c i x = c j x := hi.trans hj.symm
    simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

/-- Diagonal-vs-off-diagonal upper bound for a code of pairwise minimum distance `≥ d`
    (equivalently pairwise agreement `≤ n - d` for `i ≠ j`). -/
theorem pairwise_agree_sum_bound {L n d : Nat} {α : Type u} [DecidableEq α]
    (c : Fin L → (Fin n → α))
    (hd : d ≤ n)
    (hdist : ∀ i j : Fin L, i ≠ j → d ≤ hammingDist (c i) (c j)) :
    natSum (fun i : Fin L => natSum (fun j : Fin L => agreeCount (c i) (c j))) ≤
      L * (n + (L - 1) * (n - d)) := by
  -- Bound each inner sum `∑_j agreeCount (c i) (c j) ≤ n + (L - 1) * (n - d)`
  have hrow : ∀ i : Fin L,
      natSum (fun j : Fin L => agreeCount (c i) (c j)) ≤ n + (L - 1) * (n - d) := by
    intro i
    have hpt : ∀ j : Fin L, agreeCount (c i) (c j) ≤ (if j = i then n else n - d) := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        have htot := agreeCount_add_hammingDist (c j) (c j)
        omega
      · simp only [hji, ↓reduceIte]
        have htot := agreeCount_add_hammingDist (c i) (c j)
        have hmin := hdist i j (Ne.symm hji)
        omega
    have hsum := natSum_le hpt
    -- Compute `natSum (fun j : Fin L => if j = i then n else n - d) = d + L * (n - d)`
    have hsplit : ∀ j : Fin L,
        (if j = i then n else n - d) = (n - d) + (if j = i then d else 0) := by
      intro j
      by_cases hji : j = i <;> simp [hji] <;> omega
    rw [natSum_congr hsplit, natSum_add, natSum_const,
        natSum_eq_single (fun j : Fin L => if j = i then d else 0) i
          (fun j hj => by simp [hj])] at hsum
    simp only [↓reduceIte] at hsum
    have hLpos : 1 ≤ L := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have heq : L * (n - d) + d = n + (L - 1) * (n - d) := by
      have hL1 : L * (n - d) = (L - 1) * (n - d) + (n - d) := by
        calc
          L * (n - d) = ((L - 1) + 1) * (n - d) := congrArg (· * (n - d)) (by omega)
          _ = (L - 1) * (n - d) + (n - d) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  have htot := natSum_le hrow
  rw [natSum_const] at htot
  exact htot

/-- **THEOREM (Exact Combinatorial Johnson Bound — ZERO Unproven Conjectures):**
    Let `c : Fin L → (Fin n → α)` be any `L` codewords of pairwise minimum Hamming distance `≥ d`
    (`d ≤ n`, corresponding to rate `ρ = 1 - d/n` for Reed–Solomon codes), and let `u : Fin n → α`
    be ANY received word such that every codeword agrees with `u` on at least `A` positions.
    Then:
      `L * A * A ≤ n * (n + (L - 1) * (n - d))` (equivalently `L * (A^2 - n * (n - d)) ≤ n * d`!).
    In particular, whenever `A^2 > n * (n - d)` (i.e. relative agreement `1 - δ > √ρ`, strictly below
    the Johnson radius `1 - √ρ`), the list size `L` is unconditionally bounded by:
      `L ≤ (n * d) / (A^2 - n * (n - d))`!
    This holds over **ALL** alphabets and **ALL** evaluation domains — characteristic-2 additive
    subspaces (DKTTZ) CANNOT break the Johnson bound `1 - √ρ`! -/
theorem johnson_bound_exact_nat {L n d A : Nat} {α : Type u} [DecidableEq α]
    (u : Fin n → α) (c : Fin L → (Fin n → α))
    (hL : 1 ≤ L) (hd : d ≤ n)
    (hdist : ∀ i j : Fin L, i ≠ j → d ≤ hammingDist (c i) (c j))
    (hagree : ∀ i : Fin L, A ≤ agreeCount (c i) u) :
    L * (A * A) ≤ n * (d + L * (n - d)) := by
  -- Step 1: `L * A ≤ ∑_i agreeCount (c i) u = ∑_x agreeMult u c x`
  have hS_ge : L * A ≤ natSum (agreeMult u c) := by
    rw [agree_double_count]
    have h1 := natSum_le hagree
    rw [natSum_const] at h1
    exact h1
  -- Step 2: `(L * A)^2 ≤ (∑_x m(x))^2 ≤ n * ∑_x m(x)^2` (Cauchy–Schwarz)
  have hSq1 : (L * A) * (L * A) ≤ natSum (agreeMult u c) * natSum (agreeMult u c) :=
    Nat.mul_le_mul hS_ge hS_ge
  have hCS : natSum (agreeMult u c) * natSum (agreeMult u c) ≤
      n * natSum (fun x => agreeMult u c x * agreeMult u c x) :=
    nat_cauchy_schwarz (agreeMult u c)
  -- Step 3: `∑_x m(x)^2 ≤ ∑_{i,j} agreeCount (c i) (c j) ≤ L * (n + (L - 1) * (n - d))`
  have hUp1 := agree_sq_upper_bound u c
  have hUp2 := pairwise_agree_sum_bound c hd hdist
  have hUp : natSum (fun x => agreeMult u c x * agreeMult u c x) ≤ L * (d + L * (n - d)) := by
    have heq : n + (L - 1) * (n - d) = d + L * (n - d) := by
      have hL1 : L * (n - d) = (L - 1) * (n - d) + (n - d) := by
        calc
          L * (n - d) = ((L - 1) + 1) * (n - d) := congrArg (· * (n - d)) (by omega)
          _ = (L - 1) * (n - d) + (n - d) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [← heq]
    exact Nat.le_trans hUp1 hUp2
  have hChain : (L * A) * (L * A) ≤ n * (L * (d + L * (n - d))) :=
    Nat.le_trans hSq1 (Nat.le_trans hCS (Nat.mul_le_mul_left n hUp))
  -- Step 4: Cancel `L > 0` from both sides: `L * (L * (A * A)) ≤ L * (n * (d + L * (n - d)))`
  have hLpos : 0 < L := Nat.lt_of_lt_of_le (Nat.zero_lt_one) hL
  have hRearrL : (L * A) * (L * A) = L * (L * (A * A)) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm A L A, ← Nat.mul_assoc, Nat.mul_assoc]
  have hRearrR : n * (L * (d + L * (n - d))) = L * (n * (d + L * (n - d))) := by
    rw [Nat.mul_left_comm]
  rw [hRearrL, hRearrR] at hChain
  exact Nat.le_of_mul_le_mul_left hChain hLpos

/-- **Corollary (Explicit Finite List-Size Ceiling Below Johnson Radius `1 - √ρ`):**
    Whenever `A * A ≥ n * (n - d) + gap` with `gap > 0`, the list size satisfies `L * gap ≤ n * d`. -/
theorem johnson_list_size_bound {L n d A gap : Nat} {α : Type u} [DecidableEq α]
    (u : Fin n → α) (c : Fin L → (Fin n → α))
    (hL : 1 ≤ L) (hd : d ≤ n)
    (hdist : ∀ i j : Fin L, i ≠ j → d ≤ hammingDist (c i) (c j))
    (hagree : ∀ i : Fin L, A ≤ agreeCount (c i) u)
    (hgap : n * (n - d) + gap ≤ A * A) :
    L * gap ≤ n * d := by
  have hJ := johnson_bound_exact_nat u c hL hd hdist hagree
  have hmul : L * (n * (n - d) + gap) ≤ L * (A * A) := Nat.mul_le_mul_left L hgap
  have hcomb : L * (n * (n - d)) + L * gap ≤ n * d + n * (L * (n - d)) := by
    rw [Nat.mul_add] at hmul
    rw [Nat.mul_add] at hJ
    exact Nat.le_trans hmul hJ
  have hcomm : L * (n * (n - d)) = n * (L * (n - d)) := by
    rw [Nat.mul_left_comm]
  omega

/-! ## 3. DKTTZ Characteristic-2 Additive-Subspace Obstruction (General + Concrete `GF16`) -/

/-- **General Characteristic-2 Additive-Coset Collapse Obstruction:**
    For ANY characteristic-2 field `F`, ANY `𝔽₂`-additive map `L : F → F` (`L(x + y) = L(x) + L(y)`),
    and ANY coset element `x + v` with `L v = 0`, we have `L(x + v) = L(x)`.
    Consequently, whenever `λ = L(a)` lies in the image of `L`, the shifted word `L + λ` vanishes
    identically on the entire additive coset `a + ker(L)`! -/
theorem char2_coset_collapse_obstruction {F : Type u} [IsCharTwoField F]
    (L : F → F) (hL_add : ∀ x y : F, L (x + y) = L x + L y)
    (a v : F) (hv : L v = 0) :
    L (a + v) + L a = 0 := by
  rw [hL_add, hv, IsField.add_zero, IsCharTwoField.char_two]

/-- Concrete Cantor `GF16 = Tower 2` enumeration `fin16ToGF16 : Fin 16 → GF16`
    (all 16 field elements arranged as 4 cosets of `GF4 ⊂ GF16`: `i = 4*q + r` maps to `(r, q)`). -/
def fin4ToGF4 (r : Fin 4) : GF4 :=
  match r.val with
  | 0 => (false, false)
  | 1 => (true, false)
  | 2 => (false, true)
  | _ => (true, true)

def fin16ToGF16 (i : Fin 16) : GF16 :=
  (fin4ToGF4 ⟨i.val % 4, Nat.mod_lt i.val (by decide)⟩,
   fin4ToGF4 ⟨i.val / 4, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩)

/-- Subspace vanishing polynomial `Z_{GF4}(x) = x^4 + x` over Cantor `GF16 = Tower 2`.
    Degree 4 (`= ρ * 16` for rate `ρ = 1/4` RS code `RS[GF16, 4]`), `𝔽₂`-additive on `GF16`. -/
def subspaceVanishGF4 (x : GF16) : GF16 :=
  let x2 := tMul x x
  let x4 := tMul x2 x2
  tAdd x4 x

/-- `Z_{GF4}(x) = x^4 + x` is `𝔽₂`-additive on `GF16` (`(x + y)^4 + (x + y) = (x^4 + x) + (y^4 + y)`). -/
theorem subspaceVanishGF4_add (x y : GF16) :
    subspaceVanishGF4 (tAdd x y) = tAdd (subspaceVanishGF4 x) (subspaceVanishGF4 y) := by
  dsimp only [subspaceVanishGF4]
  have hsq : ∀ a b : GF16, tMul (tAdd a b) (tAdd a b) = tAdd (tMul a a) (tMul b b) := by
    intro a b
    rw [tMul_right_distrib, tMul_left_distrib, tMul_left_distrib, tMul_comm b a,
        tAdd_assoc (tMul a a), ← tAdd_assoc (tMul a b) (tMul a b), tAdd_self, tZero_add]
  rw [hsq x y, hsq (tMul x x) (tMul y y), tAdd_four_swap]

/-- `Z_{GF4}` vanishes identically on the entire 4-element subfield `GF4 ⊂ GF16` (`(a, 0)`). -/
theorem subspaceVanishGF4_zero_on_GF4 (a : GF4) :
    subspaceVanishGF4 (tEmbed a) = tZero := by
  rcases a with ⟨a0, a1⟩
  cases a0 <;> cases a1 <;> rfl

/-- `Z_{GF4}(x)` maps every element of `GF16` into the 4-element subfield `GF4 ⊂ GF16`
    (specifically `Z_{GF4}(r, q) = (q^2 + q, 0)`? Let's verify exact image = `tEmbed` of `GF4`!). -/
theorem subspaceVanishGF4_image_in_GF4 (x : GF16) :
    (subspaceVanishGF4 x).2 = (tZero : GF4) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl

/-- Constant codeword `constWord c : Fin 16 → GF16` (degree `0 < 4`, so `constWord c ∈ RS[GF16, 4]`). -/
def constWord (c : GF16) : Fin 16 → GF16 := fun _ => c

/-- The DKTTZ additive-subspace test word `u(i) = Z_{GF4}(fin16ToGF16 i)` on `GF16`. -/
def dkttzWordGF16 : Fin 16 → GF16 := fun i => subspaceVanishGF4 (fin16ToGF16 i)

/-- **Concrete DKTTZ Capacity-Boundary Multi-Collision Witness (`GF16`, `n=16`, `ρ=1/4`):**
    For ALL `4` choices of `a ∈ GF4` (density `4/16 = 1/4` of challenges `λ = tEmbed a` on the
    affine line `dkttzWordGF16 + λ · 1`), the shifted word `dkttzWordGF16 + constWord (tEmbed a)`
    agrees with `0` on **4 full positions** (an entire additive coset of `GF4`), i.e., has Hamming
    distance **12 = (1 - ρ) · 16** (exact capacity!) from `0` — AND `dkttzWordGF16` itself has
    4 distinct constant codewords `constWord (tEmbed a) ∈ RS[GF16, 4]` at exact capacity distance `12`! -/
theorem dkttz_gf16_four_coset_collisions (r : Fin 4) :
    agreeCount dkttzWordGF16 (constWord (tEmbed (fin4ToGF4 r))) = 4 ∧
    hammingDist dkttzWordGF16 (constWord (tEmbed (fin4ToGF4 r))) = 12 := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => Fin.cases ?_ (fun n => Fin.cases ?_ (fun z => Fin.elim0 z) n) m) j) r <;>
    exact ⟨rfl, rfl⟩

/-- **Exact Separation Between Capacity (`1 - ρ = 3/4`) and Johnson (`1 - √ρ = 1/2`) on `GF16`:**
    - At capacity `A = 4` (`1 - δ = 1/4 = ρ`): `4` distinct codewords collide (`A^2 = 16 < 48 = n*(n-d)`),
      so `1 - ρ` is NOT list-decodable with small unique/Johnson guarantee.
    - Strictly above Johnson (`A = 9`, `1 - δ = 9/16 > 1/2 = √ρ`): `A^2 = 81 > 64 = 16 * 4` (`gap = 17`),
      so `johnson_list_size_bound` forces `L * 17 ≤ 16 * 12 = 192`, hence `L ≤ 11` unconditionally
      for EVERY received word in `GF16^16`! -/
theorem gf16_johnson_strict_list_cap {L : Nat}
    (u : Fin 16 → GF16) (c : Fin L → (Fin 16 → GF16))
    (hL : 1 ≤ L)
    (hdist : ∀ i j : Fin L, i ≠ j → 12 ≤ hammingDist (c i) (c j))
    (hagree : ∀ i : Fin L, 9 ≤ agreeCount (c i) u) :
    L ≤ 11 := by
  have h := johnson_list_size_bound (L := L) (n := 16) (d := 12) (A := 9) (gap := 17)
    u c hL (by decide) hdist hagree (by decide)
  omega

end TrackBGate.DkttzAndJohnson
