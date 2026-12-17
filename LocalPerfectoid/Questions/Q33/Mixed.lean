module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.CharP.Lemmas

/-! # The mixed terms in a finite sum raised to the prime power -/

public section

namespace ScottishThirtyThree
open Finset IsUltrametricDist

variable (p : ℕ) [hp : Fact p.Prime] {A : Type*} [NormedCommRing A] [IsUltrametricDist A]

/-- In a normed ultrametric commutative ring the Frobenius defect of
two elements of norm at most `r` has norm at most `‖p‖ * r ^ p`. -/
theorem mixed_pair (a b : A) {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖(a + b) ^ p - (a ^ p + b ^ p)‖ ≤ ‖(p : A)‖ * r ^ p := by
  have h := Commute.add_pow_prime_pow_eq' hp.out (Commute.all a b) 1
  simp only [pow_one] at h
  rw [h, add_sub_cancel_left]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hr := (norm_nonneg _).trans ha
  refine norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr _) ?_
  intro i hi
  obtain ⟨hi, hi'⟩ := mem_Ioo.mp hi
  rw [mul_comm _ (Nat.cast _), ← nsmul_eq_mul]
  refine (IsUltrametricDist.norm_nsmul_le _ _).trans ((norm_mul_le _ _).trans ?_)
  calc
    _ ≤ r ^ i * r ^ (p - i) :=
      mul_le_mul ((norm_pow_le' a hi).trans (pow_le_pow_left₀ (norm_nonneg _) ha _))
        ((norm_pow_le' b (Nat.sub_pos_of_lt hi')).trans (pow_le_pow_left₀ (norm_nonneg _) hb _))
        (norm_nonneg _) (pow_nonneg hr _)
    _ = r ^ p := by rw [← pow_add, Nat.add_sub_of_le hi'.le]

/-- The same bound is independent of the size of the sum. -/
theorem mixed_sum {ι : Type*} (s : Finset ι) (a : ι → A) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ r) :
    ‖(∑ i ∈ s, a i) ^ p - ∑ i ∈ s, (a i) ^ p‖ ≤ ‖(p : A)‖ * r ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, zero_pow hp.out.ne_zero, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg (p : A)) (pow_nonneg hr _)
  | @insert i s hi ih =>
    have hs (j) (hj : j ∈ s) := ha j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi, show
        (a i + ∑ j ∈ s, a j) ^ p - ((a i) ^ p + ∑ j ∈ s, (a j) ^ p) =
        ((a i + ∑ j ∈ s, a j) ^ p - ((a i) ^ p + (∑ j ∈ s, a j) ^ p)) +
          ((∑ j ∈ s, a j) ^ p - ∑ j ∈ s, (a j) ^ p) by abel]
    exact (norm_add_le_max _ _).trans (max_le
      (mixed_pair p _ _ (ha i (mem_insert_self _ _))
        (norm_sum_le_of_forall_le_of_nonneg hr hs)) (ih hs))

end ScottishThirtyThree
