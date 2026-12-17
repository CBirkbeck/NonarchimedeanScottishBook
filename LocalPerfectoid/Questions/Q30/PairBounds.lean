module

public import LocalPerfectoid.Questions.Q30.PairFactors

/-!
# A uniform estimate for paired corrections at a cut

One shift for each threshold suffices for all words. We include the
scaling by π in every nonempty component of the mixed product.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus.Paired
open Correction Radii

/-- The shifts and the common positive gap at a cut. -/
structure Shifts (t : ℝ) where
  H : ℕ → ℤ
  N : ℕ → ℕ
  γ : ℝ
  pos : 0 < γ
  lower : ∀ i, s i < t → s i * N i < H i ∧ γ ≤ t * N i - H i
  upper : ∀ i, ¬ s i < t → (H i : ℝ) < s i * N i ∧ γ ≤ (H i : ℝ) - t * N i
  finite : Summable (fun i ↦ if s i < t then (H i : ℝ) - a * N i else b * N i - H i)

namespace Shifts
variable {t : ℝ}

theorem exists_of_cut (htb : t < b) (ht : ∀ i, t ≠ s i) : Nonempty (Shifts t) := by
  obtain ⟨H, N, γ, hγ, _, hl, hr, hs⟩ := Radii.cut htb ht
  exact ⟨⟨H, N, γ, hγ, hl, fun i hi ↦ hr i ((le_of_not_gt hi).lt_of_ne (ht i)), hs⟩⟩

variable (S : Shifts t)

def cost (i : ℕ) : ℝ :=
  if s i < t then (S.H i : ℝ) - a * S.N i else b * S.N i - S.H i

def bound := Real.exp (∑' i, S.cost i)
def error := Real.exp (-S.γ)

theorem cost_nonneg (i : ℕ) : 0 ≤ S.cost i := by
  unfold cost
  split
  · rename_i hi
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (a_lt_s i).le (Nat.cast_nonneg _)).trans
      (S.lower i hi).1.le)
  · rename_i hi
    exact sub_nonneg.mpr ((S.upper i hi).1.le.trans
      (mul_le_mul_of_nonneg_right (s_lt_b i).le (Nat.cast_nonneg _)))

theorem bound_pos : 0 < S.bound := Real.exp_pos _
theorem error_pos : 0 < S.error := Real.exp_pos _
theorem error_lt : S.error < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos S.pos)

section Mixed
variable {A : Type} [CommRing A] (π T : Aˣ) (X : ℕ → Letter → A)

/-- Use the scaled coefficient δ = πD. -/
def pair (m : ℤ) (f : ℕ → Word) (i : ℕ) : A × A :=
  let y := wordPair π T (X i) (decide (0 ≤ m)) (s i) t (S.H i) (S.N i) (f i)
  (y.1, power π T 1 0 * y.2)

def entry (z : A) (E : Finset ℕ) (f : ℕ → Word) (d m : ℤ) (J : Finset ℕ) : A :=
  mixed (power π T d m * z) E (S.pair π T X m f) J

theorem entry_free (z : A) (E : Finset ℕ) (f : ℕ → Word) (d m : ℤ)
    {J : Finset ℕ} {i : ℕ} (hi : i ∈ J) (hs : s i < t) :
    S.entry π T X z E f d m J = 0 := by
  unfold entry mixed
  split
  · rename_i h
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (h hi) ?_)
    simp [hi, pair, wordPair, hs]
  · rfl

end Mixed

section Estimates
variable {A : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]
  {π T : Aˣ} {X : ℕ → Letter → A} (hX : ∀ i x, ‖X i x‖ ≤ 1)

include hX in
theorem entry_error (ht : GaussBound π T t) {z : A} (hz : ‖z‖ ≤ 1)
    (E : Finset ℕ) (f : ℕ → Word) (d m : ℤ) :
    ‖power π T d m * z * (∏ i ∈ E, (f i).eval (X i)) -
      S.entry π T X z E f d m ∅‖ ≤ S.error * Real.exp (t * m - d) := by
  simp only [entry, mixed, Finset.empty_subset, ↓reduceIte, Finset.notMem_empty]
  rw [← mul_sub, mul_comm S.error]
  refine norm_mul_le_of_le ((norm_mul_le_of_le (ht d m) hz).trans (mul_one _).le) ?_
  exact prod_error (fun i ↦ (f i).eval (X i))
    (fun i ↦ Correction.change π T (X i ∘ tagged) (decide (0 ≤ m)) (s i) t
      (S.H i) (S.N i) (f i)) E S.error_pos.le S.error_lt.le
    (fun i _ ↦ Correction.coeff_bound (hX i) _)
    (fun i _ ↦ change_bound (X := X i ∘ tagged) (fun x ↦ hX i _) ht _
      (S.H i) (S.N i) (f i) (fun hi ↦ (S.lower i hi).2) (fun hi ↦ (S.upper i hi).2))

include hX in
theorem entry_bound {u : ℝ} (hu : GaussBound π T u) {z : A} (hz : ‖z‖ ≤ 1)
    (E : Finset ℕ) (f : ℕ → Word) (d m : ℤ) (J : Finset ℕ)
    (hi : if 0 ≤ m then a ≤ u ∧ u ≤ t else t ≤ u ∧ u ≤ b) :
    ‖S.entry π T X z E f d m J‖ ≤ S.bound * Real.exp (t * m - d) := by
  have ht : u * m ≤ t * m := by
    split at hi
    · rename_i hm
      exact mul_le_mul_of_nonneg_right hi.2 (by exact_mod_cast hm)
    · rename_i hm
      exact mul_le_mul_of_nonpos_right hi.1 (by exact_mod_cast (le_of_not_ge hm))
  unfold entry mixed
  rw [mul_comm S.bound]
  split
  · refine norm_mul_le_of_le (((norm_mul_le_of_le (hu d m) hz).trans (mul_one _).le).trans
      (Real.exp_le_exp.mpr (sub_le_sub ht le_rfl))) ?_
    apply prod_bound S.cost S.cost_nonneg S.finite
    intro i _
    have he := wordPair_bound (hX i) hu (a_lt_s i).le (s_lt_b i).le (decide (0 ≤ m))
      (by simpa only [decide_eq_true_eq] using hi) (S.H i) (S.N i) (f i)
      (fun h ↦ (S.lower i h).1) (fun h ↦ (S.upper i h).1)
    rw [Prod.norm_def, max_le_iff] at he
    split
    · have hp : ‖power π T 1 0‖ ≤ 1 :=
        (hu 1 0).trans (Real.exp_le_one_iff.mpr (by simp))
      exact (norm_mul_le_of_le hp he.2).trans (one_mul _).le
    · exact he.1
  · rw [norm_zero]
    exact mul_nonneg (Real.exp_pos _).le S.bound_pos.le

end Estimates
end Shifts
end ScottishThirty.Annulus.Paired
end
