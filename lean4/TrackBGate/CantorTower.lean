/-
  Track B Phase 0 — Mathlib-Free Lean 4.36.0 Proof Gate
  Module: TrackBGate.CantorTower

  Zero Mathlib, zero sorry, zero custom axioms, zero native_decide.
  Provides:
  1. Self-contained commutative field (`IsField`) and characteristic-2 field (`IsCharTwoField`)
     axiomatization + finite sum (`finSum`) algebra.
  2. Full Cantor Artin-Schreier quadratic tower `Tower k` (`F_0 = F_2 ⊂ F_1 = F_4 ⊂ ... ⊂ F_7 = F_{2^{128}}`),
     with exact `IsCharTwoField (Tower k)` proved for ALL `k : Nat` via Cantor's absolute trace obstruction
     `Tr(u^2 + u) = 0 ≠ 1 = Tr(β_k)`.
  3. Canonical subfield embeddings `tEmbed : Tower k → Tower (k + 1)` and iterated `tEmbedN d : Tower k → Tower (k + d)`
     certified as injective ring homomorphisms, plus `tBeta_ne_zero` for all `k`.
-/

namespace TrackBGate.CantorTower

/-! ## 1. Self-Contained Field & Characteristic-2 Field Core -/

class IsField (F : Type u) extends Zero F, One F, Add F, Neg F, Sub F, Mul F, Inv F where
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, 0 + a = a
  add_zero : ∀ a : F, a + 0 = a
  neg_add_cancel : ∀ a : F, -a + a = 0
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, 1 * a = a
  mul_one : ∀ a : F, a * 1 = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : F, (a + b) * c = a * c + b * c
  zero_ne_one : (0 : F) ≠ 1
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * a⁻¹ = 1
  inv_zero : (0 : F)⁻¹ = 0

class IsCharTwoField (F : Type u) extends IsField F where
  char_two : ∀ a : F, a + a = 0

section FieldLemmas

variable {F : Type u} [IsField F]

theorem add_neg_cancel (a : F) : a + (-a) = 0 := by
  rw [IsField.add_comm, IsField.neg_add_cancel]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun t => -a + t) h
  rw [← IsField.add_assoc, ← IsField.add_assoc, IsField.neg_add_cancel,
      IsField.zero_add, IsField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : a + c = b + c) : a = b := by
  apply add_left_cancel (a := c)
  rw [IsField.add_comm c a, IsField.add_comm c b]
  exact h

theorem neg_zero_eq : -(0 : F) = 0 := by
  apply add_right_cancel (c := (0 : F))
  rw [IsField.neg_add_cancel, IsField.zero_add]

theorem neg_neg_eq (a : F) : -(-a) = a := by
  apply add_right_cancel (c := -a)
  rw [IsField.neg_add_cancel, add_neg_cancel]

theorem neg_add_distrib (a b : F) : -(a + b) = -a + -b := by
  apply add_right_cancel (c := a + b)
  rw [IsField.neg_add_cancel, IsField.add_assoc (-a), ← IsField.add_assoc (-b) a b,
      IsField.add_comm (-b) a, IsField.add_assoc a (-b) b, IsField.neg_add_cancel,
      IsField.add_zero, IsField.neg_add_cancel]

theorem zero_mul (a : F) : (0 : F) * a = 0 := by
  apply add_left_cancel (a := (0 : F) * a)
  rw [← IsField.right_distrib, IsField.zero_add, IsField.add_zero]

theorem mul_zero (a : F) : a * (0 : F) = 0 := by
  rw [IsField.mul_comm, zero_mul]

theorem neg_mul_left (a b : F) : (-a) * b = -(a * b) := by
  apply add_right_cancel (c := a * b)
  rw [← IsField.right_distrib, IsField.neg_add_cancel, zero_mul, IsField.neg_add_cancel]

theorem neg_mul_right (a b : F) : a * (-b) = -(a * b) := by
  rw [IsField.mul_comm, neg_mul_left, IsField.mul_comm]

theorem inv_mul_cancel {a : F} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [IsField.mul_comm, IsField.mul_inv_cancel a ha]

theorem mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · apply Or.inr
    have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (fun t => a⁻¹ * t) h
    rw [← IsField.mul_assoc, inv_mul_cancel ha, IsField.one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  cases mul_eq_zero h with
  | inl h0 => exact ha h0
  | inr h0 => exact hb h0

theorem sub_self (a : F) : a - a = 0 := by
  rw [IsField.sub_eq_add_neg, add_neg_cancel]

theorem sub_zero_eq (a : F) : a - 0 = a := by
  rw [IsField.sub_eq_add_neg, neg_zero_eq, IsField.add_zero]

theorem sub_eq_zero {a b : F} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    rw [IsField.sub_eq_add_neg] at h
    have h1 : (a + -b) + b = 0 + b := congrArg (fun t => t + b) h
    rw [IsField.add_assoc, IsField.neg_add_cancel, IsField.add_zero, IsField.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact sub_self a

theorem mul_sub_left (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [IsField.sub_eq_add_neg, IsField.left_distrib, neg_mul_right, ← IsField.sub_eq_add_neg]

theorem mul_sub_right (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [IsField.sub_eq_add_neg, IsField.right_distrib, neg_mul_left, ← IsField.sub_eq_add_neg]

theorem add_four_swap (a b c d : F) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [IsField.add_assoc a b, ← IsField.add_assoc b c d, IsField.add_comm b c,
      IsField.add_assoc c b d, ← IsField.add_assoc a c]

theorem add_sub_cancel_right (a b : F) : (a + b) - b = a := by
  rw [IsField.sub_eq_add_neg, IsField.add_assoc, add_neg_cancel, IsField.add_zero]

theorem sub_add_cancel (a b : F) : (a - b) + b = a := by
  rw [IsField.sub_eq_add_neg, IsField.add_assoc, IsField.neg_add_cancel, IsField.add_zero]

theorem sub_eq_of_add_eq {a b c : F} (h : a + b = c) : a = c - b := by
  rw [← h, add_sub_cancel_right]

theorem neg_eq_self_of_char_two {K : Type u} [IsCharTwoField K] (a : K) : -a = a := by
  apply add_right_cancel (c := a)
  rw [IsField.neg_add_cancel, IsCharTwoField.char_two]

theorem sub_eq_add_of_char_two {K : Type u} [IsCharTwoField K] (a b : K) : a - b = a + b := by
  rw [IsField.sub_eq_add_neg, neg_eq_self_of_char_two]

theorem add_cancel_left_char2 {K : Type u} [IsCharTwoField K] (a b : K) : a + (a + b) = b := by
  rw [← IsField.add_assoc, IsCharTwoField.char_two, IsField.zero_add]

theorem add_cancel_right_char2 {K : Type u} [IsCharTwoField K] (a b : K) : (a + b) + b = a := by
  rw [IsField.add_assoc, IsCharTwoField.char_two, IsField.add_zero]

end FieldLemmas

/-! ## 2. Finite Sums (`finSum`) over Arbitrary Fields -/

def finSum {F : Type u} [Zero F] [Add F] : {n : Nat} → (Fin n → F) → F
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSum (fun j => f j.succ)

section FinSumLemmas

variable {F : Type u} [IsField F]

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [finSum, h ⟨0, Nat.zero_lt_succ m⟩]
      congr 1
      exact ih (fun j => h j.succ)

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [finSum, ih, IsField.zero_add]

theorem finSum_eq_zero_of_forall_zero {n : Nat} (f : Fin n → F) (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  rw [finSum_congr h, finSum_zero]

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum, IsField.add_zero]
  | succ m ih =>
      simp only [finSum, ih (fun j => f j.succ) (fun j => g j.succ)]
      exact add_four_swap _ _ _ _

theorem finSum_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ m ih =>
      simp only [finSum, ih (fun j => f j.succ), IsField.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ m ih =>
      simp only [finSum, ih (fun j => f j.succ), IsField.right_distrib]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → F) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [finSum]
      exact finSum_zero.symm
  | succ m' ih =>
      simp only [finSum]
      rw [ih (fun i j => f i.succ j), ← finSum_add]

theorem finSum_eq_single {n : Nat} (f : Fin n → F) (i0 : Fin n)
    (h : ∀ j : Fin n, j ≠ i0 → f j = 0) :
    finSum f = f i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
      revert h
      refine Fin.cases ?_ ?_ i0
      · intro h
        simp only [finSum]
        have htail : finSum (fun j : Fin m => f j.succ) = 0 := by
          apply finSum_eq_zero_of_forall_zero
          intro j
          exact h j.succ (Fin.succ_ne_zero j)
        rw [htail, IsField.add_zero]
        rfl
      · intro k h
        simp only [finSum]
        have h0 : f ⟨0, Nat.zero_lt_succ m⟩ = 0 :=
          h ⟨0, Nat.zero_lt_succ m⟩ (Ne.symm (Fin.succ_ne_zero k))
        rw [h0, IsField.zero_add]
        exact ih (fun j => f j.succ) k (fun j hj => h j.succ (fun heq => hj (Fin.succ_inj.mp heq)))

end FinSumLemmas

/-! ## 3. Concrete `𝔽₂` (`Bool`) Instance -/

instance instIsCharTwoFieldBool : IsCharTwoField Bool where
  zero := false
  one := true
  add := xor
  neg := id
  sub := xor
  mul := and
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := rfl
  char_two := by decide

/-! ## 4. Cantor Artin–Schreier Quadratic Tower `Tower k` (`F_{2^{2^k}}`) -/

/-- Cantor quadratic tower `Tower k`:
    `Tower 0 = 𝔽₂`, `Tower 1 = 𝔽₄`, `Tower 2 = 𝔽₁₆`, `Tower 3 = 𝔽₂₅₆`, ..., `Tower 7 = 𝔽_{2^{128}}`. -/
def Tower : Nat → Type
  | 0 => Bool
  | k + 1 => Tower k × Tower k

@[instance_reducible]
def instDecidableEqTower : ∀ k : Nat, DecidableEq (Tower k)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | k + 1 =>
      letI := instDecidableEqTower k
      inferInstanceAs (DecidableEq (Tower k × Tower k))

attribute [instance] instDecidableEqTower

def tZero : {k : Nat} → Tower k
  | 0 => false
  | _ + 1 => (tZero, tZero)

def tOne : {k : Nat} → Tower k
  | 0 => true
  | _ + 1 => (tOne, tZero)

/-- Canonical subfield embedding `Tower k ↪ Tower (k + 1)` (`a ↦ a + 0 · w_{k+1}`). -/
def tEmbed {k : Nat} (a : Tower k) : Tower (k + 1) := (a, tZero)

/-- Iterated subfield embedding `Tower k ↪ Tower (k + d)`. -/
def tEmbedN {k : Nat} : (d : Nat) → Tower k → Tower (k + d)
  | 0, a => a
  | d + 1, a => tEmbed (tEmbedN d a)

/-- Artin–Schreier generator `w_{k+1} ∈ Tower (k + 1)` satisfying `w_{k+1}^2 + w_{k+1} = β_k`. -/
def wGen (k : Nat) : Tower (k + 1) := (tZero, tOne)

/-- Cantor tower constant `β_k = w_1 · w_2 · ... · w_k ∈ Tower k` (`β_0 = 1 ∈ 𝔽₂`). -/
def tBeta : (k : Nat) → Tower k
  | 0 => true
  | k + 1 => (tZero, tBeta k)

/-- Absolute trace `Tr_{F_k / 𝔽₂} : Tower k → Bool`. -/
def towerTrace : {k : Nat} → Tower k → Bool
  | 0, b => b
  | _ + 1, x => towerTrace x.2

/-- Exact characteristic-2 addition on `Tower k`. -/
def tAdd : {k : Nat} → Tower k → Tower k → Tower k
  | 0, a, b => xor a b
  | _ + 1, x, y => (tAdd x.1 y.1, tAdd x.2 y.2)

/-- Exact Artin–Schreier multiplication on `Tower (k + 1) = Tower k [w] / (w^2 + w + β_k)`:
    `(a + b w)(c + d w) = (a c + β_k b d) + (a d + b c + b d) w`. -/
def tMul : {k : Nat} → Tower k → Tower k → Tower k
  | 0, a, b => and a b
  | k + 1, x, y =>
      (tAdd (tMul x.1 y.1) (tMul (tBeta k) (tMul x.2 y.2)),
       tAdd (tAdd (tMul x.1 y.2) (tMul x.2 y.1)) (tMul x.2 y.2))

/-- Relative quadratic norm `N_{k+1/k}(a + b w) = a*(a + b) + β_k * b^2`. -/
def tNorm {k : Nat} (x : Tower (k + 1)) : Tower k :=
  tAdd (tMul x.1 (tAdd x.1 x.2)) (tMul (tBeta k) (tMul x.2 x.2))

/-- Totalized recursive quadratic tower-norm inversion (`towerInv 0 = 0`, `x ≠ 0 → x * towerInv x = 1`). -/
def towerInv : {k : Nat} → Tower k → Tower k
  | 0, x => x
  | _ + 1, x =>
      let ab := tAdd x.1 x.2
      let nInv := towerInv (tNorm x)
      (tMul nInv ab, tMul nInv x.2)

/-! ### Part 4A: Commutative Characteristic-2 Ring Axioms for ALL `Tower k` -/

theorem tAdd_assoc : ∀ {k : Nat} (a b c : Tower k), tAdd (tAdd a b) c = tAdd a (tAdd b c)
  | 0, a, b, c => by cases a <;> cases b <;> cases c <;> rfl
  | _ + 1, a, b, c => Prod.ext (tAdd_assoc a.1 b.1 c.1) (tAdd_assoc a.2 b.2 c.2)

theorem tAdd_comm : ∀ {k : Nat} (a b : Tower k), tAdd a b = tAdd b a
  | 0, a, b => by cases a <;> cases b <;> rfl
  | _ + 1, a, b => Prod.ext (tAdd_comm a.1 b.1) (tAdd_comm a.2 b.2)

theorem tZero_add : ∀ {k : Nat} (a : Tower k), tAdd tZero a = a
  | 0, a => by cases a <;> rfl
  | _ + 1, a => Prod.ext (tZero_add a.1) (tZero_add a.2)

theorem tAdd_zero : ∀ {k : Nat} (a : Tower k), tAdd a tZero = a
  | 0, a => by cases a <;> rfl
  | _ + 1, a => Prod.ext (tAdd_zero a.1) (tAdd_zero a.2)

theorem tAdd_self : ∀ {k : Nat} (a : Tower k), tAdd a a = tZero
  | 0, a => by cases a <;> rfl
  | _ + 1, a => Prod.ext (tAdd_self a.1) (tAdd_self a.2)

theorem tAdd_four_swap {k : Nat} (a b c d : Tower k) :
    tAdd (tAdd a b) (tAdd c d) = tAdd (tAdd a c) (tAdd b d) := by
  rw [tAdd_assoc a b, ← tAdd_assoc b c d, tAdd_comm b c, tAdd_assoc c b d, ← tAdd_assoc a c]

theorem tZero_ne_tOne : ∀ {k : Nat}, (tZero : Tower k) ≠ tOne
  | 0 => by decide
  | _ + 1 => fun h => tZero_ne_tOne (congrArg Prod.fst h)

theorem tMul_comm : ∀ {k : Nat} (a b : Tower k), tMul a b = tMul b a
  | 0, a, b => by cases a <;> cases b <;> rfl
  | _ + 1, a, b => by
      apply Prod.ext
      · dsimp only [tMul]
        rw [tMul_comm a.1 b.1, tMul_comm a.2 b.2]
      · dsimp only [tMul]
        rw [tMul_comm a.1 b.2, tMul_comm a.2 b.1, tAdd_comm (tMul b.2 a.1), tMul_comm a.2 b.2]

theorem tZero_mul : ∀ {k : Nat} (a : Tower k), tMul tZero a = tZero
  | 0, a => by cases a <;> rfl
  | _ + 1, a => by
      apply Prod.ext
      · dsimp only [tMul, tZero]
        rw [tZero_mul a.1, tZero_mul a.2, tMul_comm _ tZero, tZero_mul, tZero_add]
      · dsimp only [tMul, tZero]
        rw [tZero_mul a.2, tZero_mul a.1, tZero_add, tZero_add]

theorem tMul_zero {k : Nat} (a : Tower k) : tMul a tZero = tZero := by
  rw [tMul_comm, tZero_mul]

theorem tOne_mul : ∀ {k : Nat} (a : Tower k), tMul tOne a = a
  | 0, a => by cases a <;> rfl
  | _ + 1, a => by
      apply Prod.ext
      · dsimp only [tMul, tOne]
        rw [tOne_mul a.1, tZero_mul a.2, tMul_zero, tAdd_zero]
      · dsimp only [tMul, tOne]
        rw [tOne_mul a.2, tZero_mul a.1, tZero_mul a.2, tAdd_zero, tAdd_zero]

theorem tMul_one {k : Nat} (a : Tower k) : tMul a tOne = a := by
  rw [tMul_comm, tOne_mul]

theorem tMul_left_distrib : ∀ {k : Nat} (a b c : Tower k),
    tMul a (tAdd b c) = tAdd (tMul a b) (tMul a c)
  | 0, a, b, c => by cases a <;> cases b <;> cases c <;> rfl
  | k + 1, a, b, c => by
      apply Prod.ext
      · dsimp only [tMul, tAdd]
        rw [tMul_left_distrib a.1 b.1 c.1, tMul_left_distrib a.2 b.2 c.2,
            tMul_left_distrib (tBeta k), tAdd_four_swap]
      · dsimp only [tMul, tAdd]
        rw [tMul_left_distrib a.1 b.2 c.2, tMul_left_distrib a.2 b.1 c.1,
            tMul_left_distrib a.2 b.2 c.2,
            tAdd_four_swap (tMul a.1 b.2) (tMul a.1 c.2) (tMul a.2 b.1) (tMul a.2 c.1),
            tAdd_four_swap]

theorem tMul_right_distrib {k : Nat} (a b c : Tower k) :
    tMul (tAdd a b) c = tAdd (tMul a c) (tMul b c) := by
  rw [tMul_comm, tMul_left_distrib, tMul_comm c a, tMul_comm c b]

theorem tMul_assoc : ∀ {k : Nat} (a b c : Tower k),
    tMul (tMul a b) c = tMul a (tMul b c)
  | 0, a, b, c => by cases a <;> cases b <;> cases c <;> rfl
  | k + 1, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩ => by
      let β := tBeta k
      apply Prod.ext
      · -- First coordinate: both sides expand to
        -- a1 b1 c1 + β(a2 b2 c1 + a1 b2 c2 + a2 b1 c2 + a2 b2 c2)
        dsimp only [tMul]
        rw [tMul_right_distrib, tMul_right_distrib, tMul_right_distrib,
            tMul_left_distrib, tMul_left_distrib, tMul_left_distrib,
            tMul_left_distrib, tMul_left_distrib, tMul_left_distrib]
        simp only [tMul_assoc]
        rw [tMul_left_distrib (tBeta k)]
        have h2 : tMul a1 (tMul (tBeta k) (tMul b2 c2)) = tMul (tBeta k) (tMul a1 (tMul b2 c2)) := by
          rw [← tMul_assoc, tMul_comm a1 (tBeta k), tMul_assoc]
        rw [h2]
        let t0 := tMul a1 (tMul b1 c1)
        let t1 := tMul (tBeta k) (tMul a2 (tMul b2 c1))
        let t2 := tMul (tBeta k) (tMul a1 (tMul b2 c2))
        let t3 := tMul (tBeta k) (tMul a2 (tMul b1 c2))
        let t4 := tMul (tBeta k) (tMul a2 (tMul b2 c2))
        change tAdd (tAdd t0 t1) (tAdd (tAdd t2 t3) t4) =
               tAdd (tAdd t0 t2) (tAdd (tAdd t3 t1) t4)
        rw [tAdd_assoc t0 t1, tAdd_assoc t0 t2]
        congr 1
        rw [← tAdd_assoc t1 (tAdd t2 t3) t4, ← tAdd_assoc t2 (tAdd t3 t1) t4]
        congr 1
        rw [tAdd_comm t3 t1, ← tAdd_assoc t2 t1 t3, tAdd_comm t2 t1, tAdd_assoc t1 t2 t3]
      · -- Second coordinate:
        dsimp only [tMul]
        rw [tMul_right_distrib, tMul_right_distrib, tMul_right_distrib,
            tMul_right_distrib, tMul_right_distrib,
            tMul_left_distrib, tMul_left_distrib, tMul_left_distrib,
            tMul_left_distrib, tMul_left_distrib]
        simp only [tMul_assoc]
        have hβ : tMul a2 (tMul (tBeta k) (tMul b2 c2)) = tMul (tBeta k) (tMul a2 (tMul b2 c2)) := by
          rw [← tMul_assoc, tMul_comm a2 (tBeta k), tMul_assoc]
        rw [hβ]
        let x1 := tMul a1 (tMul b1 c2)
        let x2 := tMul (tBeta k) (tMul a2 (tMul b2 c2))
        let x3 := tMul a1 (tMul b2 c1)
        let x4 := tMul a2 (tMul b1 c1)
        let x5 := tMul a2 (tMul b2 c1)
        let x6 := tMul a1 (tMul b2 c2)
        let x7 := tMul a2 (tMul b1 c2)
        let x8 := tMul a2 (tMul b2 c2)
        change tAdd (tAdd (tAdd x1 x2) (tAdd (tAdd x3 x4) x5)) (tAdd (tAdd x6 x7) x8) =
               tAdd (tAdd (tAdd (tAdd x1 x3) x6) (tAdd x4 x2)) (tAdd (tAdd x7 x5) x8)
        rw [← tAdd_assoc (tAdd (tAdd x1 x2) (tAdd (tAdd x3 x4) x5)) (tAdd x6 x7) x8]
        rw [← tAdd_assoc (tAdd (tAdd (tAdd x1 x3) x6) (tAdd x4 x2)) (tAdd x7 x5) x8]
        congr 1
        calc
          tAdd (tAdd (tAdd x1 x2) (tAdd (tAdd x3 x4) x5)) (tAdd x6 x7)
              = tAdd (tAdd (tAdd x1 x2) (tAdd x3 x4)) (tAdd x5 (tAdd x6 x7)) := by
                  rw [← tAdd_assoc (tAdd x1 x2) (tAdd x3 x4) x5, tAdd_assoc]
          _ = tAdd (tAdd (tAdd x1 x3) (tAdd x2 x4)) (tAdd (tAdd x6 x7) x5) := by
                  rw [tAdd_four_swap x1 x2 x3 x4, tAdd_comm x5 (tAdd x6 x7)]
          _ = tAdd (tAdd (tAdd x1 x3) (tAdd x4 x2)) (tAdd x6 (tAdd x7 x5)) := by
                  rw [tAdd_comm x2 x4, tAdd_assoc x6 x7 x5]
          _ = tAdd (tAdd (tAdd x1 x3) x6) (tAdd (tAdd x4 x2) (tAdd x7 x5)) := by
                  rw [tAdd_four_swap (tAdd x1 x3) (tAdd x4 x2) x6 (tAdd x7 x5)]
          _ = tAdd (tAdd (tAdd (tAdd x1 x3) x6) (tAdd x4 x2)) (tAdd x7 x5) := by
                  rw [← tAdd_assoc]

/-! ### Part 4B: Cantor Absolute Trace Obstruction & `IsCharTwoField (Tower k)` for ALL `k` -/

theorem towerTrace_tAdd : ∀ {k : Nat} (x y : Tower k),
    towerTrace (tAdd x y) = xor (towerTrace x) (towerTrace y)
  | 0, _, _ => rfl
  | _ + 1, x, y => towerTrace_tAdd x.2 y.2

theorem towerTrace_sq : ∀ {k : Nat} (x : Tower k),
    towerTrace (tMul x x) = towerTrace x
  | 0, x => by cases x <;> rfl
  | _ + 1, ⟨a, b⟩ => by
      dsimp only [towerTrace, tMul]
      rw [tMul_comm b a, tAdd_self (tMul a b), tZero_add]
      exact towerTrace_sq b

theorem towerTrace_tBeta : ∀ (k : Nat), towerTrace (tBeta k) = true
  | 0 => rfl
  | k + 1 => towerTrace_tBeta k

/-- **Cantor Artin–Schreier Irreducibility Obstruction:**
    For EVERY tower level `k` and EVERY `u ∈ Tower k`, `u^2 + u ≠ β_k`. -/
theorem cantor_as_no_root {k : Nat} (u : Tower k) :
    tAdd (tMul u u) u ≠ tBeta k := by
  intro h
  have ht := congrArg towerTrace h
  rw [towerTrace_tAdd, towerTrace_sq, towerTrace_tBeta] at ht
  cases htu : towerTrace u <;> simp [htu] at ht

theorem tBeta_ne_zero : ∀ (k : Nat), tBeta k ≠ tZero
  | 0 => by decide
  | k + 1 => fun h => tBeta_ne_zero k (congrArg Prod.snd h)

/-- Inductive proof that `Tower k` is a commutative field of characteristic 2 for EVERY `k : Nat`,
    with `towerInv` as exact totalized multiplicative inverse (`0⁻¹ = 0`). -/
theorem tower_field_aux : ∀ (k : Nat),
    (towerInv (k := k) tZero = tZero) ∧
    (∀ x : Tower k, x ≠ tZero → tMul x (towerInv x) = tOne)
  | 0 => by
      refine ⟨rfl, ?_⟩
      intro x hx
      cases x
      · exact absurd rfl hx
      · rfl
  | k + 1 => by
      rcases tower_field_aux k with ⟨hInv0, hInvMul⟩
      -- Helper: no zero divisors at level k
      have hNoZeroDiv : ∀ u v : Tower k, tMul u v = tZero → u = tZero ∨ v = tZero := by
        intro u v huv
        by_cases hu : u = tZero
        · exact Or.inl hu
        · right
          have h1 := congrArg (fun z => tMul (towerInv u) z) huv
          rw [← tMul_assoc, tMul_comm (towerInv u) u, hInvMul u hu, tOne_mul, tMul_zero] at h1
          exact h1
      -- Helper: norm is nonzero for every nonzero element of Tower (k + 1)
      have hNormNeZero : ∀ x : Tower (k + 1), x ≠ tZero → tNorm x ≠ tZero := by
        rintro ⟨a, b⟩ hab hnorm
        by_cases hb : b = tZero
        · subst hb
          have ha : a ≠ tZero := fun ha0 => hab (Prod.ext ha0 rfl)
          dsimp only [tNorm] at hnorm
          rw [tAdd_zero, tZero_mul, tMul_zero, tAdd_zero] at hnorm
          cases hNoZeroDiv a a hnorm with
          | inl h0 => exact ha h0
          | inr h0 => exact ha h0
        · -- Multiply `a*(a + b) + β_k * b^2 = 0` by `(b⁻¹)^2` to get `u^2 + u = β_k`
          let bi := towerInv b
          have hbi : tMul b bi = tOne := hInvMul b hb
          have hbi2 : tMul (tMul b b) (tMul bi bi) = tOne := by
            calc
              tMul (tMul b b) (tMul bi bi)
                  = tMul (tMul b bi) (tMul b bi) := by
                      rw [tMul_assoc b b (tMul bi bi), ← tMul_assoc b bi bi,
                          tMul_comm b bi, tMul_assoc bi b bi, ← tMul_assoc b bi,
                          tMul_comm b bi]
              _ = tMul tOne tOne := by rw [hbi]
              _ = tOne := tOne_mul tOne
          let u := tMul a bi
          have hscale := congrArg (fun z => tMul z (tMul bi bi)) hnorm
          rw [tZero_mul] at hscale
          dsimp only [tNorm] at hscale
          rw [tMul_right_distrib, tMul_left_distrib, tMul_right_distrib] at hscale
          have ht1 : tMul (tMul a a) (tMul bi bi) = tMul u u := by
            dsimp only [u]
            rw [tMul_assoc a a (tMul bi bi), ← tMul_assoc a bi bi,
                tMul_comm a bi, tMul_assoc bi a bi, ← tMul_assoc a bi, tMul_comm a bi]
          have ht2 : tMul (tMul a b) (tMul bi bi) = u := by
            dsimp only [u]
            rw [tMul_assoc a b (tMul bi bi), ← tMul_assoc b bi bi, hbi, tOne_mul]
          have ht3 : tMul (tMul (tBeta k) (tMul b b)) (tMul bi bi) = tBeta k := by
            rw [tMul_assoc, hbi2, tMul_one]
          rw [ht1, ht2, ht3] at hscale
          have hroot : tAdd (tMul u u) u = tBeta k := by
            have hadd := congrArg (fun z => tAdd z (tBeta k)) hscale
            rw [tAdd_assoc, tAdd_self, tAdd_zero, tZero_add] at hadd
            exact hadd
          exact cantor_as_no_root u hroot
      refine ⟨?_, ?_⟩
      · -- towerInv tZero = tZero
        apply Prod.ext
        · dsimp only [towerInv, tZero]
          rw [tZero_add, tMul_zero]
        · dsimp only [towerInv, tZero]
          rw [tMul_zero]
      · -- x ≠ 0 → x * towerInv x = tOne
        rintro ⟨a, b⟩ hx
        have hn : tNorm (a, b) ≠ tZero := hNormNeZero (a, b) hx
        let nInv := towerInv (tNorm (a, b))
        have hnn : tMul (tNorm (a, b)) nInv = tOne := hInvMul (tNorm (a, b)) hn
        apply Prod.ext
        · dsimp only [towerInv, tMul, tOne]
          change tAdd (tMul a (tMul nInv (tAdd a b))) (tMul (tBeta k) (tMul b (tMul nInv b))) = tOne
          have hp1 : tMul a (tMul nInv (tAdd a b)) = tMul (tMul a (tAdd a b)) nInv := by
            rw [tMul_comm nInv (tAdd a b), ← tMul_assoc]
          have hp2 : tMul (tBeta k) (tMul b (tMul nInv b)) =
              tMul (tMul (tBeta k) (tMul b b)) nInv := by
            rw [tMul_comm nInv b, ← tMul_assoc b b nInv, ← tMul_assoc]
          rw [hp1, hp2, ← tMul_right_distrib]
          exact hnn
        · dsimp only [towerInv, tMul, tOne]
          change tAdd (tAdd (tMul a (tMul nInv b)) (tMul b (tMul nInv (tAdd a b))))
                      (tMul b (tMul nInv b)) = tZero
          rw [tMul_left_distrib nInv a b, tMul_left_distrib b (tMul nInv a) (tMul nInv b)]
          have heq1 : tMul a (tMul nInv b) = tMul b (tMul nInv a) := by
            rw [← tMul_assoc, tMul_comm a nInv, tMul_assoc, tMul_comm a b,
                ← tMul_assoc, tMul_comm nInv b, tMul_assoc]
          rw [heq1, ← tAdd_assoc, tAdd_self, tZero_add, tAdd_self]

/-- **Master Theorem:** Every Cantor Artin–Schreier tower level `Tower k` (`𝔽₂, 𝔽₄, 𝔽₁₆, 𝔽₂₅₆, ..., 𝔽_{2^{128}}, ...`)
    is a commutative field of characteristic 2 with totalized norm-inversion `towerInv`. -/
instance instIsCharTwoFieldTower (k : Nat) : IsCharTwoField (Tower k) where
  zero := tZero
  one := tOne
  add := tAdd
  neg := id
  sub := tAdd
  mul := tMul
  inv := towerInv
  add_assoc := tAdd_assoc
  add_comm := tAdd_comm
  zero_add := tZero_add
  add_zero := tAdd_zero
  neg_add_cancel := tAdd_self
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := tMul_assoc
  mul_comm := tMul_comm
  one_mul := tOne_mul
  mul_one := tMul_one
  left_distrib := tMul_left_distrib
  right_distrib := tMul_right_distrib
  zero_ne_one := tZero_ne_tOne
  mul_inv_cancel := (tower_field_aux k).2
  inv_zero := (tower_field_aux k).1
  char_two := tAdd_self

/-! ### Part 4C: Subfield Embedding Homomorphisms & Artin–Schreier Generator Identity -/

theorem tEmbed_zero {k : Nat} : tEmbed (tZero : Tower k) = tZero := rfl

theorem tEmbed_one {k : Nat} : tEmbed (tOne : Tower k) = tOne := rfl

theorem tEmbed_add {k : Nat} (a b : Tower k) :
    tEmbed (tAdd a b) = tAdd (tEmbed a) (tEmbed b) :=
  Prod.ext rfl (tZero_add tZero).symm

theorem tEmbed_mul {k : Nat} (a b : Tower k) :
    tEmbed (tMul a b) = tMul (tEmbed a) (tEmbed b) := by
  apply Prod.ext
  · dsimp only [tEmbed, tMul]
    rw [tZero_mul, tMul_zero, tAdd_zero]
  · dsimp only [tEmbed, tMul]
    rw [tMul_zero, tZero_mul, tZero_mul, tZero_add, tZero_add]

theorem tEmbed_injective {k : Nat} {a b : Tower k} (h : tEmbed a = tEmbed b) : a = b :=
  congrArg Prod.fst h

theorem tEmbedN_zero {k : Nat} : ∀ (d : Nat), tEmbedN d (tZero : Tower k) = tZero
  | 0 => rfl
  | d + 1 => by simp only [tEmbedN, tEmbedN_zero d, tEmbed_zero]

theorem tEmbedN_one {k : Nat} : ∀ (d : Nat), tEmbedN d (tOne : Tower k) = tOne
  | 0 => rfl
  | d + 1 => by simp only [tEmbedN, tEmbedN_one d, tEmbed_one]

theorem tEmbedN_add {k : Nat} : ∀ (d : Nat) (a b : Tower k),
    tEmbedN d (tAdd a b) = tAdd (tEmbedN d a) (tEmbedN d b)
  | 0, _, _ => rfl
  | d + 1, a, b => by simp only [tEmbedN, tEmbedN_add d a b, tEmbed_add]

theorem tEmbedN_mul {k : Nat} : ∀ (d : Nat) (a b : Tower k),
    tEmbedN d (tMul a b) = tMul (tEmbedN d a) (tEmbedN d b)
  | 0, _, _ => rfl
  | d + 1, a, b => by simp only [tEmbedN, tEmbedN_mul d a b, tEmbed_mul]

theorem tEmbedN_injective {k : Nat} : ∀ (d : Nat) {a b : Tower k},
    tEmbedN d a = tEmbedN d b → a = b
  | 0, _, _, h => h
  | d + 1, _, _, h => tEmbedN_injective d (tEmbed_injective h)

/-- Artin–Schreier generator identity: `w_{k+1}^2 + w_{k+1} = β_k` inside `Tower (k + 1)`. -/
theorem wGen_sq_add_wGen (k : Nat) :
    tAdd (tMul (wGen k) (wGen k)) (wGen k) = tEmbed (tBeta k) := by
  apply Prod.ext
  · dsimp only [wGen, tEmbed, tAdd, tMul]
    rw [tZero_mul, tOne_mul, tMul_one, tZero_add, tAdd_zero]
  · dsimp only [wGen, tEmbed, tAdd, tMul]
    rw [tZero_mul, tOne_mul, tOne_mul, tZero_add, tZero_add, tAdd_self]

/-- Convenience aliases for concrete Cantor tower fields. -/
abbrev GF2 := Tower 0
abbrev GF4 := Tower 1
abbrev GF16 := Tower 2
abbrev GF256 := Tower 3
abbrev GF2_16 := Tower 4
abbrev GF2_128 := Tower 7

end TrackBGate.CantorTower
