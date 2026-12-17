module
public import LocalPerfectoid.Questions.Q20.BoundaryProduct
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # A common bound on all images of an integral element -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Polynomial

variable {A : Type} [NormedCommRing A]

/-- A Cauchy bound permitting zero rings and arbitrary contractive maps.
The target norm need only be power-multiplicative. -/
lemma integral_bound {R : Type} [NormedCommRing R] (h₁ : ‖(1 : R)‖ ≤ 1)
    (hp : IsPowMul (‖·‖ : R → ℝ)) (f : A →+* R) (hf : ∀ a, ‖f a‖ ≤ ‖a‖)
    {P : A[X]} (hP : P.Monic) {x : R} (hx : P.eval₂ f x = 0) :
    ‖x‖ ≤ max 1 (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖) := by
  by_contra! h
  have h1 : 1 < ‖x‖ := (le_max_left _ _).trans_lt h
  have h2 : 0 < ‖x‖ := zero_lt_one.trans h1
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul] at hx
  have hd : 0 < P.natDegree := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Finset.range_zero, Finset.sum_empty, pow_zero, zero_add] at hx
    exact (norm_pos_iff.mp h2) ((subsingleton_of_zero_eq_one hx.symm).elim _ _)
  have he := congrArg norm (eq_neg_of_add_eq_zero_left hx)
  have hpow : ‖x ^ P.natDegree‖ = ‖x‖ ^ P.natDegree := hp x hd
  rw [norm_neg, hpow] at he
  have hu (i) (hi : i ∈ Finset.range P.natDegree) :
      ‖f (P.coeff i) * x ^ i‖ ≤ ‖P.coeff i‖ * ‖x‖ ^ (P.natDegree - 1) := by
    have hi' : i < P.natDegree := Finset.mem_range.mp hi
    have hi'' : ‖x ^ i‖ ≤ ‖x‖ ^ i := by
      cases i with
      | zero => rw [pow_zero, pow_zero]; exact h₁
      | succ i => exact norm_pow_le' _ i.succ_pos
    exact (norm_mul_le _ _).trans (mul_le_mul (hf _)
      (hi''.trans (pow_le_pow_right₀ h1.le (by omega))) (norm_nonneg _) (norm_nonneg _))
  have ht := (norm_sum_le _ _).trans (Finset.sum_le_sum hu)
  rw [he, ← Finset.sum_mul] at ht
  have hl := mul_lt_mul_of_pos_right ((le_max_right _ _).trans_lt h)
    (pow_pos h2 (P.natDegree - 1))
  rw [← pow_succ', Nat.sub_add_cancel hd] at hl
  exact hl.not_ge ht

variable {B : Type} [CommRing B] [Algebra A B]
    {E : ℕ → Type} [∀ i, NormedCommRing (E i)]
    (h : ∀ i, ‖(1 : E i)‖ ≤ 1) (hp : ∀ i, IsPowMul (‖·‖ : E i → ℝ))
    (f : ∀ i, B →+* E i) (hf : ∀ i a, ‖f i (algebraMap A B a)‖ ≤ ‖a‖)

include h hp hf in
lemma bounded_family {b : B} (hb : IsIntegral A b) :
    ∃ r : ℝ, ∀ i, ‖f i b‖ ≤ r := by
  obtain ⟨P, hP, hb⟩ := hb
  refine ⟨max 1 (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖), ?_⟩
  intro i
  apply integral_bound (h i) (hp i) ((f i).comp (algebraMap A B)) (hf i) hP
  rw [← hom_eval₂, hb, map_zero]

end ScottishTwenty.Shell
end
