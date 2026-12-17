module

public import LocalPerfectoid.Questions.Q30.Radii
public import LocalPerfectoid.Questions.Q30.Rational
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive correction variables at one threshold

A monomial in the symbols at one index is a word, with repetitions.
The two mutually inductive types implement the finite stages of §1 of
`notes/Problem30Stalk.md`. Separate orderings of a monomial have their
own correction letters. The recursion also allows L = 0, though the
denominators selected by `uniform_term` are always positive. The same
bounds apply to these extra letters. Writing derivatives as lists of
terms avoids collecting identical coefficients in small characteristic.

`uniform_term` bounds the proposed lift of one scalar term, including
every mixed coefficient, and bounds the error at the cut. `factor_rule`
and `factor_off` verify the derivative equations for the factors.
Identifying the completed rings at a cut and assembling the lifts into
a surjectivity proof are separate steps.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Correction

mutual
  /-- An initial variable or a fresh variable attached to an earlier word. -/
  inductive Letter
    | initial (n : ℕ)
    | aux (h : ℤ) (L : ℕ) (f : Word)

  /-- Monomials involving just the variables of one index. -/
  inductive Word
    | one
    | cons (x : Letter) (xs : Word)
end

def Word.letters : Word → List Letter
  | .one => []
  | .cons x f => x :: f.letters

/-- Each term in a derivative has nonnegative degree and Gauss weight
at most one at the threshold. -/
structure Term (s : ℝ) where
  d : ℤ
  m : ℕ
  coeff : List Letter
  bound : s * m ≤ d

variable {s : ℝ}

def Term.up (h : ℤ) (L : ℕ) (hs : s * L < h) (x : Term s) : Term s where
  d := h + x.d
  m := L + x.m
  coeff := x.coeff
  bound := by push_cast; rw [mul_add]; exact add_le_add hs.le x.bound

def Term.down (h : ℤ) (L : ℕ) (hs : ¬ s * L < h) (x : Term s) (hx : L ≤ x.m) :
    Term s where
  d := x.d - h
  m := x.m - L
  coeff := x.coeff
  bound := by
    rw [Nat.cast_sub hx, mul_sub, Int.cast_sub]
    exact sub_le_sub x.bound (le_of_not_gt hs)

/-- Truncate to degrees at least L and shift them back by L. -/
def high (h : ℤ) (L : ℕ) (hs : ¬ s * L < h) : List (Term s) → List (Term s)
  | [] => []
  | x :: xs => if hx : L ≤ x.m then x.down h L hs hx :: high h L hs xs else high h L hs xs

def low (L : ℕ) (xs : List (Term s)) := xs.filter fun x ↦ decide (x.m < L)

mutual
  /-- The prescription for differentiating each independent variable. -/
  def Letter.deriv (s : ℝ) : Letter → List (Term s)
    | .initial n => [⟨⌈s * n⌉, n, [], Int.le_ceil _⟩]
    | .aux h L f =>
      if hs : s * L < h then (f.deriv s).map (Term.up h L hs) else high h L hs (f.deriv s)

  /-- The Leibniz rule, retaining every term with its multiplicity. -/
  def Word.deriv (s : ℝ) : Word → List (Term s)
    | .one => []
    | .cons x f =>
      ((x.deriv s).map fun t ↦ { t with coeff := f.letters ++ t.coeff }) ++
      ((f.deriv s).map fun t ↦ { t with coeff := [x] ++ t.coeff })
end

section Algebra
variable {R : Type} [CommRing R] (π T : Rˣ) (X : Letter → R)

def power (d m : ℤ) : R := ↑(π ^ d * T ^ m)

theorem power_add (d m e n : ℤ) :
    power π T (d + e) (m + n) = power π T d m * power π T e n := by
  simp only [power, zpow_add, Units.val_mul]
  ring

theorem power_cancel (d m : ℤ) :
    power π T d m * power π T (-d) (-m) = 1 := by
  rw [← power_add]; simp [power]

def Word.eval (f : Word) : R := (f.letters.map X).prod

def Term.eval (x : Term s) : R := power π T x.d x.m * (x.coeff.map X).prod

def value (xs : List (Term s)) : R := (xs.map (Term.eval π T X)).sum

@[simp] theorem value_nil : value (s := s) π T X [] = 0 := rfl

@[simp] theorem value_cons (x : Term s) (xs : List (Term s)) :
    value π T X (x :: xs) = x.eval π T X + value π T X xs := by
  simp [value]

theorem value_up (h : ℤ) (L : ℕ) (hs : s * L < h) (xs : List (Term s)) :
    value π T X (xs.map (Term.up h L hs)) = power π T h L * value π T X xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, value_cons, ih, value_cons, mul_add]
    simp only [Term.eval, Term.up, Nat.cast_add, power_add, mul_assoc]

theorem value_high (h : ℤ) (L : ℕ) (hs : ¬ s * L < h) (xs : List (Term s)) :
    value π T X xs - power π T h L * value π T X (high h L hs xs) =
      value π T X (low L xs) := by
  induction xs with
  | nil => simp [low, high]
  | cons x xs ih =>
    by_cases hx : L ≤ x.m
    · have he : power π T h L * (x.down h L hs hx).eval π T X = x.eval π T X := by
        simp only [Term.eval, Term.down, Nat.cast_sub hx, ← mul_assoc, ← power_add,
          add_sub_cancel]
      simp only [high, dite_eq_left hx, low, List.filter_cons, decide_eq_true_eq,
        ite_eq_right (not_lt_of_ge hx), value_cons, mul_add, he, add_sub_add_left_eq_sub]
      exact ih
    · simp only [high, dite_eq_right hx, low, List.filter_cons, decide_eq_true_eq,
        ite_eq_left (lt_of_not_ge hx), value_cons, add_sub_assoc]
      rw [ih]; rfl

theorem value_left (h : ℤ) (L : ℕ) (hs : s * L < h) (f : Word) :
    value π T X (f.deriv s) -
      power π T (-h) (-L) * value π T X ((Letter.aux h L f).deriv s) = 0 := by
  rw [Letter.deriv, dite_eq_left hs, value_up, ← mul_assoc, mul_comm (power π T (-h) _),
    power_cancel, one_mul, sub_self]

theorem value_right (h : ℤ) (L : ℕ) (hs : (h : ℝ) < s * L) (f : Word) :
    value π T X (f.deriv s) -
      power π T h L * value π T X ((Letter.aux h L f).deriv s) =
      value π T X (low L (f.deriv s)) := by
  rw [Letter.deriv, dite_eq_right (not_lt_of_ge hs.le), value_high]

theorem value_append (xs ys : List (Term s)) :
    value π T X (xs ++ ys) = value π T X xs + value π T X ys := by simp [value]

theorem value_mul (c : List Letter) (xs : List (Term s)) :
    value π T X (xs.map fun t ↦ { t with coeff := c ++ t.coeff }) =
      (c.map X).prod * value π T X xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, value_cons, ih, value_cons, mul_add]
    simp only [Term.eval, List.map_append, List.prod_append, mul_left_comm]

/-- The list prescription computes the actual derivative on words. The
target may differ from the source, as for the inner evaluations. -/
theorem deriv_word {K : Type} [CommRing K] (r : K →+* R) (D : K →+ R)
    (rule : ∀ a b, D (a * b) = r a * D b + r b * D a)
    (v : Letter → K) (weight : ∀ x, D (v x) = value π T (r ∘ v) (x.deriv s))
    (f : Word) : D (f.eval v) = value π T (r ∘ v) (f.deriv s) := by
  cases f with
  | one =>
    have h := rule 1 1
    simp only [one_mul, map_one] at h
    simp only [Word.eval, Word.letters, List.map_nil, List.prod_nil, Word.deriv, value_nil]
    exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← h, add_zero])
  | cons x f =>
    have ih := deriv_word r D rule v weight f
    rw [Word.deriv, value_append, value_mul, value_mul π T (r ∘ v) [x] (f.deriv s)]
    change D (v x * f.eval v) = _
    rw [rule, ih, weight]
    simp [Word.eval, map_list_prod, List.map_map, add_comm]

end Algebra

section Estimates
variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
  {π T : Rˣ} {X : Letter → R} {u : ℝ}

omit [IsUltrametricDist R] in
theorem coeff_bound (hX : ∀ x, ‖X x‖ ≤ 1) (xs : List Letter) :
    ‖(xs.map X).prod‖ ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    exact (norm_mul_le_of_le (hX x) ih).trans (one_mul _).le

/-- A Gauss evaluation at radius u. Only an upper bound is needed. -/
def GaussBound (π T : Rˣ) (u : ℝ) :=
  ∀ (d m : ℤ), ‖power π T d m‖ ≤ Real.exp (u * m - d)

theorem value_bound (hX : ∀ x, ‖X x‖ ≤ 1) (hu : GaussBound π T u)
    (xs : List (Term s)) (C : ℝ) (hC : ∀ x ∈ xs, u * x.m - x.d ≤ C) :
    ‖value π T X xs‖ ≤ Real.exp C := by
  induction xs with
  | nil => rw [value_nil, norm_zero]; exact (Real.exp_pos _).le
  | cons x xs ih =>
    rw [value_cons]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
      (ih fun y hy ↦ hC y (List.mem_cons_of_mem _ hy)))
    refine (norm_mul_le_of_le (hu x.d x.m) (coeff_bound hX x.coeff)).trans ?_
    rw [mul_one, Real.exp_le_exp, Int.cast_natCast]
    exact hC x (List.mem_cons_self ..)

/-- All recursive derivatives are contractive at every inner radius. -/
theorem inner_bound (hX : ∀ x, ‖X x‖ ≤ 1) (hu : GaussBound π T u)
    (hus : u ≤ s) (xs : List (Term s)) :
    ‖value π T X xs‖ ≤ 1 := by
  rw [← Real.exp_zero]
  exact value_bound hX hu xs 0 fun x _ ↦
    sub_nonpos.mpr ((mul_le_mul_of_nonneg_right hus (Nat.cast_nonneg _)).trans x.bound)

/-- The norm loss of a right correction depends on the index, never
on the degree or number of terms in the word. -/
theorem right_bound (hX : ∀ x, ‖X x‖ ≤ 1) (hu : GaussBound π T u)
    {b : ℝ} (hub : u ≤ b) (hsb : s ≤ b) (h : ℤ) (L : ℕ) (hs : (h : ℝ) < s * L)
    (f : Word) :
    ‖value π T X (f.deriv s) -
      power π T h L * value π T X ((Letter.aux h L f).deriv s)‖ ≤
      Real.exp (b * L - h) := by
  rw [value_right π T X h L hs]
  refine value_bound hX hu _ _ ?_
  intro x hx
  have hm : x.m < L := of_decide_eq_true (List.mem_filter.mp hx).2
  have hu' := mul_le_mul_of_nonneg_right hub (Nat.cast_nonneg x.m)
  have hs' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm.le : (x.m : ℝ) ≤ L)
    (sub_nonneg.mpr hsb)
  linarith [x.bound]

omit [NormOneClass R] [IsUltrametricDist R] in
theorem shift_bound (hX : ∀ x, ‖X x‖ ≤ 1) (hu : GaussBound π T u)
    (d m : ℤ) (x : Letter) {C : ℝ} (hC : u * m - d ≤ C) :
    ‖power π T d m * X x‖ ≤ Real.exp C := by
  exact (norm_mul_le_of_le (hu d m) (hX x)).trans (by
    rw [mul_one, Real.exp_le_exp]; exact hC)

omit [NormOneClass R] in
theorem norm_diff_le {x y : R} {C : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) :
    ‖x - y‖ ≤ C := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hy))

/-- Simultaneously control the value and derivative of a left replacement. -/
theorem left_estimate (hX : ∀ x, ‖X x‖ ≤ 1) (hu : GaussBound π T u)
    {a : ℝ} (hau : a ≤ u) (has : a ≤ s) (h : ℤ) (L : ℕ) (hs : s * L < h)
    (f : Word) :
    ‖f.eval X - power π T (-h) (-L) * X (.aux h L f)‖ ≤ Real.exp (h - a * L) ∧
    value π T X (f.deriv s) -
      power π T (-h) (-L) * value π T X ((Letter.aux h L f).deriv s) = 0 := by
  refine ⟨norm_diff_le ((coeff_bound hX f.letters).trans ?_) (shift_bound hX hu _ _ _ ?_),
    value_left π T X h L hs f⟩
  · exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_right has (Nat.cast_nonneg _)).trans hs.le))
  · push_cast; linarith [mul_le_mul_of_nonneg_right hau (Nat.cast_nonneg L)]

/-- Simultaneously control the value and derivative of a right replacement. -/
theorem right_estimate (hX : ∀ x, ‖X x‖ ≤ 1) (hu : GaussBound π T u)
    {b : ℝ} (hub : u ≤ b) (hsb : s ≤ b) (h : ℤ) (L : ℕ) (hs : (h : ℝ) < s * L)
    (f : Word) :
    ‖f.eval X - power π T h L * X (.aux h L f)‖ ≤ Real.exp (b * L - h) ∧
    ‖value π T X (f.deriv s) -
      power π T h L * value π T X ((Letter.aux h L f).deriv s)‖ ≤ Real.exp (b * L - h) := by
  refine ⟨norm_diff_le ((coeff_bound hX f.letters).trans ?_) (shift_bound hX hu _ _ _ ?_),
    right_bound hX hu hub hsb h L hs f⟩
  · exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr
      (hs.le.trans (mul_le_mul_of_nonneg_right hsb (Nat.cast_nonneg _))))
  · push_cast; exact sub_le_sub (mul_le_mul_of_nonneg_right hub (Nat.cast_nonneg _)) le_rfl

end Estimates
section Products
variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]

omit [IsUltrametricDist R] in
/-- One factor per index makes the norm bound independent of the word lengths
and of the finite set of active indices. Applies also in the graph norm. -/
theorem prod_bound (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (E : Finset ℕ) (y : ℕ → R) (hy : ∀ i ∈ E, ‖y i‖ ≤ Real.exp (c i)) :
    ‖∏ i ∈ E, y i‖ ≤ Real.exp (∑' i, c i) := by
  refine (Finset.norm_prod_le E y).trans ?_
  have he := Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (y i)) hy
  rw [← Real.exp_sum] at he
  exact he.trans (Real.exp_le_exp.mpr (hs.sum_le_tsum E fun i _ ↦ hc i))

/-- At the overlap the product error is bounded by the largest individual
error. In particular there is no multiplicity or cardinality loss. -/
theorem prod_error (x z : ℕ → R) (E : Finset ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hx : ∀ i ∈ E, ‖x i‖ ≤ 1) (hz : ∀ i ∈ E, ‖z i‖ ≤ δ) :
    ‖(∏ i ∈ E, x i) - ∏ i ∈ E, (x i - z i)‖ ≤ δ := by
  induction E using Finset.induction_on with
  | empty => simpa using hd
  | @insert i E hi ih =>
    have hi' := Finset.mem_insert_self i E
    have hy := norm_diff_le (hx i hi') ((hz i hi').trans hd')
    have hu := ih (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hz j (Finset.mem_insert_of_mem hj))
    have hv : ‖∏ j ∈ E, x j‖ ≤ 1 := by
      refine (Finset.norm_prod_le E x).trans ?_
      simpa using Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg (x j))
        (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj) : ∀ j ∈ E, ‖x j‖ ≤ 1)
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have he (a b : R) : x i * a - (x i - z i) * b =
        z i * a + (x i - z i) * (a - b) := by ring
    rw [he]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((norm_mul_le_of_le (hz i hi') hv).trans (mul_one _).le)
        ((norm_mul_le_of_le hy hu).trans (one_mul _).le))

end Products

theorem gauss_of_norms {K : Type} [NormedField K] {π T : Kˣ} {u : ℝ}
    (hπ : ‖(π : K)‖ = Real.exp (-1)) (hT : ‖(T : K)‖ = Real.exp u) :
    GaussBound π T u := by
  intro d m
  simp only [power, Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow,
    hπ, hT, ← Real.exp_intCast_mul, ← Real.exp_add, Real.exp_le_exp]
  exact le_of_eq (by ring)

section Factors
variable {R : Type} [CommRing R]

/-- Use the inverse shift on the left and the forward shift on the right. -/
def change (π T : Rˣ) (X : Letter → R) (left : Bool) (s t : ℝ)
    (h : ℤ) (L : ℕ) (f : Word) : R :=
  if left then
    if s < t then power π T (-h) (-L) * X (.aux h L f) else 0
  else
    if s < t then 0 else power π T h L * X (.aux h L f)

/-- The two coefficients of a modified factor. For s < t its derivative
vanishes on the left by `value_left`, and the free coordinate on the right
is chosen to be zero. -/
def factor (π T : Rˣ) (X : Letter → R) (left : Bool) (s t : ℝ)
    (h : ℤ) (L : ℕ) (f : Word) : R × R :=
  (f.eval X - change π T X left s t h L f,
   if s < t then 0 else
     if left then value π T X (f.deriv s) else
       value π T X (f.deriv s) -
         power π T h L * value π T X ((Letter.aux h L f).deriv s))

end Factors

section Cut
variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
  {π T : Rˣ} {X : Letter → R} {a b u t γ : ℝ}

omit [NormOneClass R] [IsUltrametricDist R] in
theorem change_bound (hX : ∀ x, ‖X x‖ ≤ 1) (ht : GaussBound π T t)
    (left : Bool) (h : ℤ) (L : ℕ) (f : Word)
    (hl : s < t → γ ≤ t * L - h) (hr : ¬ s < t → γ ≤ (h : ℝ) - t * L) :
    ‖change π T X left s t h L f‖ ≤ Real.exp (-γ) := by
  unfold change
  split
  · split
    · rename_i hst
      apply shift_bound hX ht
      push_cast; linarith [hl hst]
    · rw [norm_zero]; exact (Real.exp_pos _).le
  · split
    · rw [norm_zero]; exact (Real.exp_pos _).le
    · rename_i hst
      apply shift_bound hX ht
      push_cast; linarith [hr hst]

theorem factor_bound (hX : ∀ x, ‖X x‖ ≤ 1) (hu : GaussBound π T u)
    (has : a ≤ s) (hsb : s ≤ b) (left : Bool)
    (hi : if left then a ≤ u ∧ u ≤ t else t ≤ u ∧ u ≤ b)
    (h : ℤ) (L : ℕ) (f : Word)
    (hl : s < t → s * L < h) (hr : ¬ s < t → (h : ℝ) < s * L) :
    ‖factor π T X left s t h L f‖ ≤
      Real.exp (if s < t then (h : ℝ) - a * L else b * L - h) := by
  have hf : ‖f.eval X‖ ≤ 1 := coeff_bound hX _
  rw [Prod.norm_def, max_le_iff]
  by_cases hst : s < t
  · have hc : 1 ≤ Real.exp (h - a * L) := Real.one_le_exp_iff.mpr
      (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right has (Nat.cast_nonneg _)).trans (hl hst).le))
    cases left <;> simp only [factor, change, hst, Bool.false_eq_true, ↓reduceIte, sub_zero,
      norm_zero] at hi ⊢
    · exact ⟨hf.trans hc, zero_le_one.trans hc⟩
    · exact ⟨(left_estimate hX hu hi.1 has h L (hl hst) f).1, zero_le_one.trans hc⟩
  · have hc : 1 ≤ Real.exp (b * L - h) := Real.one_le_exp_iff.mpr
      (sub_nonneg.mpr ((hr hst).le.trans (mul_le_mul_of_nonneg_right hsb (Nat.cast_nonneg _))))
    cases left <;> simp only [factor, change, hst, Bool.false_eq_true, ↓reduceIte, sub_zero] at hi ⊢
    · exact right_estimate hX hu hi.2 hsb h L (hr hst) f
    · exact ⟨hf.trans hc, (inner_bound hX hu (hi.2.trans (le_of_not_gt hst)) _).trans hc⟩

end Cut

open Radii

/-- A single choice of the auxiliary variables for a cut works on both
sides, in every Gauss evaluation, for every finite set of active indices,
and with arbitrary multiplicities in the words. At the cut the scalar
error is strictly below one. On each half the bound applies simultaneously
to every mixed coefficient of the indicated product. -/
theorem uniform_correction {t : ℝ} (htb : t < b) (ht : ∀ i, t ≠ Radii.s i) :
    ∃ (H : ℕ → ℤ) (D : ℕ → ℕ) (M δ : ℝ), 0 < M ∧ 0 < δ ∧ δ < 1 ∧
      (∀ i, 0 < D i) ∧
      (∀ i, Radii.s i < t → Radii.s i * D i < H i) ∧
      (∀ i, t < Radii.s i → (H i : ℝ) < Radii.s i * D i) ∧
      ∀ {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
        (π T : Rˣ) (X : ℕ → Letter → R), (∀ i x, ‖X i x‖ ≤ 1) →
        ∀ (left : Bool) (E : Finset ℕ) (f : ℕ → Word),
          let y := fun i ↦ factor π T (X i) left (Radii.s i) t (H i) (D i) (f i)
          (GaussBound π T t → ‖(∏ i ∈ E, (f i).eval (X i)) - ∏ i ∈ E, (y i).1‖ ≤ δ) ∧
          (∀ (u : ℝ), (if left then a ≤ u ∧ u ≤ t else t ≤ u ∧ u ≤ b) →
            GaussBound π T u → ∀ (J : Finset ℕ),
              ‖∏ i ∈ E, if i ∈ J then (y i).2 else (y i).1‖ ≤ M) := by
  obtain ⟨H, D, γ, hγ, hD, hl, hr, hsum⟩ := cut htb ht
  have hr' (i : ℕ) (hi : ¬ Radii.s i < t) :=
    hr i ((le_of_not_gt hi).lt_of_ne (ht i))
  let c (i : ℕ) := if Radii.s i < t then (H i : ℝ) - a * D i else b * D i - H i
  have hc (i : ℕ) : 0 ≤ c i := by
    unfold c
    split
    · rename_i hi
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (a_lt_s i).le (Nat.cast_nonneg _)).trans
        (hl i hi).1.le)
    · rename_i hi
      exact sub_nonneg.mpr ((hr' i hi).1.le.trans
        (mul_le_mul_of_nonneg_right (s_lt_b i).le (Nat.cast_nonneg _)))
  have hδ := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ)
  refine ⟨H, D, Real.exp (∑' i, c i), Real.exp (-γ), Real.exp_pos _, Real.exp_pos _, hδ, hD,
    fun i hi ↦ (hl i hi).1, fun i hi ↦ (hr i hi).1, ?_⟩
  intro R _ _ _ π T X hX left E f y
  constructor
  · intro hgt
    exact prod_error (fun i ↦ (f i).eval (X i))
      (fun i ↦ change π T (X i) left (Radii.s i) t (H i) (D i) (f i))
      E (Real.exp_pos _).le hδ.le (fun i _ ↦ coeff_bound (hX i) _)
      (fun i _ ↦ change_bound (hX i) hgt left (H i) (D i) (f i)
        (fun hi ↦ (hl i hi).2) (fun hi ↦ (hr' i hi).2))
  · intro u hi hgu J
    apply prod_bound c hc hsum
    intro i _
    have he := factor_bound (hX i) hgu (a_lt_s i).le (s_lt_b i).le left hi
      (H i) (D i) (f i) (fun h ↦ (hl i h).1) (fun h ↦ (hr' i h).1)
    rw [Prod.norm_def, max_le_iff] at he
    split
    · exact he.2
    · exact he.1

/-- Apply the simultaneous estimate to a Laurent term. The factor z can
include an arbitrary p-th power of a constant and a unit-weight Tate
monomial. The sign of m chooses which of the two halves carries the lift. -/
theorem uniform_term {t : ℝ} (htb : t < b) (ht : ∀ i, t ≠ Radii.s i) :
    ∃ (H : ℕ → ℤ) (D : ℕ → ℕ) (M δ : ℝ), 0 < M ∧ 0 < δ ∧ δ < 1 ∧
      (∀ i, 0 < D i) ∧
      (∀ i, Radii.s i < t → Radii.s i * D i < H i) ∧
      (∀ i, t < Radii.s i → (H i : ℝ) < Radii.s i * D i) ∧
      ∀ {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
        (π T : Rˣ) (X : ℕ → Letter → R), (∀ i x, ‖X i x‖ ≤ 1) →
        ∀ (E : Finset ℕ) (f : ℕ → Word) (d m : ℤ) (z : R), ‖z‖ ≤ 1 →
          let y := fun i ↦ factor π T (X i) (decide (0 ≤ m)) (Radii.s i) t (H i) (D i) (f i)
          let A := power π T d m * z
          let w := Real.exp (t * m - d)
          (GaussBound π T t →
            ‖A * (∏ i ∈ E, (f i).eval (X i)) - A * (∏ i ∈ E, (y i).1)‖ ≤ δ * w) ∧
          (∀ u : ℝ, (if 0 ≤ m then a ≤ u ∧ u ≤ t else t ≤ u ∧ u ≤ b) →
            GaussBound π T u → ∀ (J : Finset ℕ),
              ‖A * (∏ i ∈ E, if i ∈ J then (y i).2 else (y i).1)‖ ≤ M * w) := by
  obtain ⟨H, D, M, δ, hM, hδ, hδ', hD, hl, hr, h⟩ := uniform_correction htb ht
  refine ⟨H, D, M, δ, hM, hδ, hδ', hD, hl, hr, ?_⟩
  intro R _ _ _ π T X hX E f d m z hz y A w
  obtain ⟨herr, hsize⟩ := h π T X hX (decide (0 ≤ m)) E f
  constructor
  · intro hgt
    rw [← mul_sub, mul_comm δ]
    exact norm_mul_le_of_le ((norm_mul_le_of_le (hgt d m) hz).trans (mul_one _).le) (herr hgt)
  · intro u hu hgu J
    have hwt : u * m ≤ t * m := by
      split at hu
      · rename_i hm
        exact mul_le_mul_of_nonneg_right hu.2 (by exact_mod_cast hm)
      · rename_i hm
        exact mul_le_mul_of_nonpos_right hu.1 (by exact_mod_cast (le_of_not_ge hm))
    have hA : ‖A‖ ≤ w := ((norm_mul_le_of_le (hgu d m) hz).trans (mul_one _).le).trans
      (Real.exp_le_exp.mpr (sub_le_sub hwt le_rfl))
    rw [mul_comm M]
    exact norm_mul_le_of_le hA (hsize u (by simpa only [decide_eq_true_eq] using hu) hgu J)

section Rational
open Rational
variable {F K : Type} [Field F] [CommRing K]

/-- The rational function field with one copy of the alphabet at each index. -/
abbrev Coeff (F : Type) [Field F] := RatField (ℕ × Letter) F

def letterVar (F : Type) [Field F] (i : ℕ) (x : Letter) : Coeff F :=
  algebraMap _ _ (MvPolynomial.X (i, x) : MvPolynomial (ℕ × Letter) F)

variable (π T : Kˣ) (r : Coeff F →+* K) (i : ℕ)

/-- A concrete assignment for the auxiliary part of the rational derivation. -/
def extra (s : ℝ) (p : ℕ × Letter) : K :=
  if p.1 = i then value π T (r ∘ letterVar F i) (p.2.deriv s) else 0

def derivative (s : ℝ) : Coeff F →+ K :=
  diff r (extra π T r i s)

theorem derivative_symbol (x : Letter) :
    derivative π T r i s (letterVar F i x) =
      value π T (r ∘ letterVar F i) (x.deriv s) := by
  simp [derivative, letterVar, diff_X, extra]

theorem derivative_off {j : ℕ} (hji : j ≠ i) (x : Letter) :
    derivative π T r i s (letterVar F j x) = 0 := by
  simp [derivative, letterVar, diff_X, extra, hji]

theorem derivative_word (f : Word) :
    derivative π T r i s (f.eval (letterVar F i)) =
      value π T (r ∘ letterVar F i) (f.deriv s) :=
  deriv_word π T r _ (leibniz r _) _ (derivative_symbol π T r i) f

theorem derivative_left (h : ℤ) (L : ℕ) (hs : s * L < h) (f : Word) :
    derivative π T r i s (f.eval (letterVar F i)) -
      power π T (-h) (-L) * derivative π T r i s (letterVar F i (.aux h L f)) = 0 := by
  rw [derivative_word, derivative_symbol, value_left π T _ h L hs]

theorem derivative_right (h : ℤ) (L : ℕ) (hs : (h : ℝ) < s * L) (f : Word) :
    derivative π T r i s (f.eval (letterVar F i)) -
      power π T h L * derivative π T r i s (letterVar F i (.aux h L f)) =
      value π T (r ∘ letterVar F i) (low L (f.deriv s)) := by
  rw [derivative_word, derivative_symbol, value_right π T _ h L hs]

end Rational

section Compatibility
variable {A B : Type} [CommRing A] [CommRing B] (π T : Aˣ) (X : Letter → A)
  (π' T' : Bˣ) (r : A →+* B) (D : A →+ B)
  (rule : ∀ x y, D (x * y) = r x * D y + r y * D x)
  (hr : ∀ d m, r (power π T d m) = power π' T' d m)
  (hp : ∀ d m, D (power π T d m) = 0)

include hr in
theorem map_value (xs : List (Term s)) :
    r (value π T X xs) = value π' T' (r ∘ X) xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [value_cons, map_add, ih, Term.eval, map_mul, hr, map_list_prod, List.map_map]

include rule hr hp in
/-- The derivative coordinate used in the product bound satisfies the
actual graph equation at each constrained index. The right-hand ring
imposes no constraint on indices already free at the cut. -/
theorem factor_rule (hx : ∀ x, D (X x) = value π' T' (r ∘ X) (x.deriv s))
    (left : Bool) (t : ℝ) (h : ℤ) (L : ℕ) (f : Word)
    (hl : s < t → s * L < h) (active : s < t → left = true) :
    D (factor π T X left s t h L f).1 = r (factor π T X left s t h L f).2 := by
  have hf := deriv_word π' T' r D rule X hx f
  have hm := map_value (s := s) π T X π' T' r hr
  by_cases hst : s < t
  · rw [active hst]
    simp only [factor, change, hst, ↓reduceIte, map_sub, hf, rule, hp, hx, hr, mul_zero,
      add_zero, map_zero]
    exact value_left π' T' (r ∘ X) h L (hl hst) f
  cases left <;>
    simp only [factor, change, hst, Bool.false_eq_true, ↓reduceIte, map_sub, hf, rule, hp,
      hx, hr, mul_zero, add_zero, sub_zero, map_mul, hm]

include rule hp in
/-- A different index kills both coordinates, including the retained
low-degree terms of a right replacement. -/
theorem factor_off (hx : ∀ x, D (X x) = 0)
    (left : Bool) (s t : ℝ) (h : ℤ) (L : ℕ) (f : Word) :
    D (factor π T X left s t h L f).1 = 0 ∧
    D (factor π T X left s t h L f).2 = 0 := by
  have hprod (xs : List Letter) : D (xs.map X).prod = 0 := by
    induction xs with
    | nil =>
      have he := rule 1 1
      simp only [one_mul, map_one] at he
      rw [List.map_nil, List.prod_nil]
      exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← he, add_zero])
    | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, rule, hx, ih, mul_zero, mul_zero, add_zero]
  have hv (xs : List (Term s)) : D (value π T X xs) = 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [value_cons, map_add, ih, Term.eval, rule, hp, hprod, mul_zero, mul_zero, add_zero,
        add_zero]
  cases left <;> by_cases hst : s < t <;>
    simp [factor, change, hst, Word.eval, rule, hp, hx, hprod, hv]

end Compatibility

end ScottishThirty.Correction
end
