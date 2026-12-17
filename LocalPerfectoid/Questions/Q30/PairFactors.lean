module

public import LocalPerfectoid.Questions.Q30.Paired
public import LocalPerfectoid.Questions.Q30.Expansion

/-!
# Correcting a word in the paired table

On the right the unscaled derivative of the corrected word retains its
partner letter. The left correction annihilates the derivative exactly.
No other index acts on either entry.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus.Paired
open Correction

variable {s : ℝ}

section Algebra
variable {R : Type} [CommRing R] (π T : Rˣ) (X : Letter → R)

/-- Reuse the scalar change with the even tag of each new pair. -/
def tagged : Letter → Letter
  | .initial n => .initial n
  | .aux h L f => w h L f

def wordPair (left : Bool) (s t : ℝ) (h : ℤ) (L : ℕ) (f : Word) : R × R :=
  (f.eval X - Correction.change π T (X ∘ tagged) left s t h L f,
   if s < t then 0 else
     if left then value π T X (derive (table s) f.letters) else
       value π T X (derive (table s) f.letters) -
         power π T h L * value π T X (table s (w h L f)))

variable (D : R →+ R) (rule : ∀ x y, D (x * y) = x * D y + y * D x)
    (hp : ∀ d m, D (power π T d m) = 0)

include rule hp in
theorem wordPair_rule (hx : ∀ x, D (X x) = value π T X (table s x))
    (left : Bool) (t : ℝ) (h : ℤ) (L : ℕ) (f : Word)
    (hl : s < t → s * L < h) (active : s < t → left = true) :
    D (wordPair π T X left s t h L f).1 = (wordPair π T X left s t h L f).2 := by
  have hf : D (f.eval X) = _ := deriv_letters π T X D rule hx f.letters
  by_cases hst : s < t
  · rw [active hst]
    simp only [wordPair, Correction.change, hst, ↓reduceIte, Function.comp_apply, tagged,
      map_sub, hf, rule, hp, hx, mul_zero, add_zero]
    rw [eval_upper π T X h L f (hl hst), ← mul_assoc, mul_comm (power π T (-h) _),
      power_cancel, one_mul, sub_self]
  cases left <;>
    simp only [wordPair, Correction.change, hst, Bool.false_eq_true, ↓reduceIte,
      Function.comp_apply, tagged, map_sub, hf, rule, hp, hx, mul_zero, add_zero, sub_zero]

include rule hp in
theorem wordPair_off (hx : ∀ x, D (X x) = 0)
    (left : Bool) (s t : ℝ) (h : ℤ) (L : ℕ) (f : Word) :
    D (wordPair π T X left s t h L f).1 = 0 ∧
    D (wordPair π T X left s t h L f).2 = 0 := by
  have hprod (xs : List Letter) : D (xs.map X).prod = 0 := by
    induction xs with
    | nil =>
      have he := rule 1 1
      simp only [one_mul] at he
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
    simp [wordPair, Correction.change, hst, Word.eval, rule, hp, hx, hprod, hv]

theorem map_wordPair {B : Type} [CommRing B] (π' T' : Bˣ) (r : R →+* B)
    (hr : ∀ d m, r (power π T d m) = power π' T' d m)
    (left : Bool) (s t : ℝ) (h : ℤ) (L : ℕ) (f : Word) :
    let y := wordPair π T X left s t h L f
    (r y.1, r y.2) = wordPair π' T' (r ∘ X) left s t h L f := by
  have hv := map_value (s := s) π T X π' T' r hr
  simp only [wordPair, Correction.change, Word.eval, map_sub, apply_ite r, map_mul, map_zero,
    hr, map_list_prod, List.map_map, hv, Function.comp_apply]

end Algebra

section Bounds
variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
  {π T : Rˣ} {X : Letter → R} {a b u t : ℝ}

theorem wordPair_bound (hX : ∀ x, ‖X x‖ ≤ 1) (hu : GaussBound π T u)
    (has : a ≤ s) (hsb : s ≤ b) (left : Bool)
    (hi : if left then a ≤ u ∧ u ≤ t else t ≤ u ∧ u ≤ b)
    (h : ℤ) (L : ℕ) (f : Word)
    (hl : s < t → s * L < h) (hr : ¬ s < t → (h : ℝ) < s * L) :
    ‖wordPair π T X left s t h L f‖ ≤
      Real.exp (if s < t then (h : ℝ) - a * L else b * L - h) := by
  have hf : ‖f.eval X‖ ≤ 1 := Correction.coeff_bound hX _
  rw [Prod.norm_def, max_le_iff]
  by_cases hst : s < t
  · have hc : 1 ≤ Real.exp (h - a * L) := Real.one_le_exp_iff.mpr
      (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right has (Nat.cast_nonneg _)).trans (hl hst).le))
    cases left <;> simp only [wordPair, Correction.change, hst, Bool.false_eq_true, ↓reduceIte,
      sub_zero,
      norm_zero] at hi ⊢
    · exact ⟨hf.trans hc, zero_le_one.trans hc⟩
    · exact ⟨(left_estimate hX hu hi.1 has h L (hl hst) f).1, zero_le_one.trans hc⟩
  · have hc : 1 ≤ Real.exp (b * L - h) := Real.one_le_exp_iff.mpr
      (sub_nonneg.mpr ((hr hst).le.trans (mul_le_mul_of_nonneg_right hsb (Nat.cast_nonneg _))))
    cases left <;> simp only [wordPair, Correction.change, hst, Bool.false_eq_true, ↓reduceIte,
      sub_zero] at hi ⊢
    · exact right_estimate hX hu hi.2 hsb h L (hr hst) f
    · exact ⟨hf.trans hc, (inner_bound hX hu (hi.2.trans (le_of_not_gt hst)) _).trans hc⟩

end Bounds
end ScottishThirty.Annulus.Paired
end
