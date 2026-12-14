module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

/-!
# Recovering a nearby root from a Taylor coefficient
-/

open Polynomial

namespace ScottishBookTame

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

private theorem derivative_lt_of_avoid (t : K) {r : ℝ} (hr : 0 ≤ r)
    (P : K[X]) (ha : ∀ b, P.eval b = 0 → r < ‖t - b‖) :
    ‖P.derivative.eval t‖ * r < ‖P.eval t‖ := by
  have h := IsAlgClosed.splits P
  induction h using Submonoid.closure_induction with
  | mem P hP =>
    rcases hP with (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · have hn : a ≠ 0 := by
        intro h
        exact (not_lt.mpr hr) (by simpa using ha t (by simp [h]))
      simpa using norm_pos_iff.mpr hn
    · simpa using ha (-a) (by simp)
  | one => simp
  | mul P Q _ _ ihP ihQ =>
    have iP := ihP (fun b hb ↦ ha b (by simp [hb]))
    have iQ := ihQ (fun b hb ↦ ha b (by simp [hb]))
    have pP := lt_of_le_of_lt (mul_nonneg (norm_nonneg _) hr) iP
    have pQ := lt_of_le_of_lt (mul_nonneg (norm_nonneg _) hr) iQ
    rw [derivative_mul, eval_add, eval_mul, eval_mul, eval_mul, norm_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hr)
    rw [norm_mul, norm_mul, max_mul_of_nonneg _ _ hr]
    apply max_lt
    · rw [mul_right_comm]
      exact mul_lt_mul_of_pos_right iP pQ
    · rw [mul_assoc]
      exact mul_lt_mul_of_pos_left iQ pP

/-- A simple root estimate in an ultrametric algebraically closed field.
No condition on the second or higher derivatives is needed. -/
theorem near_root (P : K[X]) (t : K) (hd : P.derivative.eval t ≠ 0) :
    ∃ b : K, P.eval b = 0 ∧ ‖t - b‖ ≤ ‖P.eval t‖ / ‖P.derivative.eval t‖ := by
  by_contra! h
  have hlt := derivative_lt_of_avoid t (div_nonneg (norm_nonneg _) (norm_nonneg _)) P h
  rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hd)] at hlt
  exact lt_irrefl _ hlt

private theorem coeff_le_of_avoid (t : K) {r : ℝ} (hr : 0 ≤ r)
    (P : K[X]) (ha : ∀ b, P.eval b = 0 → r ≤ ‖t - b‖) (n : ℕ) :
    ‖(taylor t P).coeff n‖ * r ^ n ≤ ‖P.eval t‖ := by
  have h := IsAlgClosed.splits P
  induction h using Submonoid.closure_induction generalizing n with
  | mem P hP =>
    rcases hP with (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · cases n <;> simp
    · match n with
      | 0 => simp
      | 1 => simpa using ha (-a) (by simp)
      | n + 2 => simp [coeff_X]
  | one =>
    rw [taylor_one]
    cases n <;> simp only [coeff_C_zero, coeff_C_succ, norm_zero, zero_mul, eval_one,
      pow_zero, mul_one, le_refl, norm_nonneg]
  | mul P Q _ _ ihP ihQ =>
    rw [taylor_mul, coeff_mul, eval_mul, norm_mul]
    obtain ⟨⟨i, j⟩, hij, hs⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (show (Finset.antidiagonal n).Nonempty from ⟨(0, n), by simp⟩)
      (fun ij ↦ (taylor t P).coeff ij.1 * (taylor t Q).coeff ij.2)
    apply le_trans (mul_le_mul_of_nonneg_right hs (pow_nonneg hr n))
    have he : i + j = n := Finset.mem_antidiagonal.mp hij
    rw [norm_mul, ← he, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (ihP (fun b hb ↦ ha b (by simp [hb])) i)
      (ihQ (fun b hb ↦ ha b (by simp [hb])) j) (mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
      (norm_nonneg _)

/-- The open ball about `t` of radius `r` meets the zero locus of a nonzero polynomial
precisely when some positive Taylor term strictly dominates the constant at radius `r`. -/
theorem near_root_iff (P : K[X]) (hP : P ≠ 0) (t : K) {r : ℝ} (hr : 0 < r) :
    (∃ b : K, P.eval b = 0 ∧ ‖t - b‖ < r) ↔
    ∃ n : ℕ, 0 < n ∧ ‖P.eval t‖ < ‖(taylor t P).coeff n‖ * r ^ n := by
  constructor
  · rintro ⟨b, hb, hbt⟩
    by_cases het : P.eval t = 0
    · have hdeg : P.natDegree ≠ 0 := by
        intro h
        rw [eq_C_of_natDegree_eq_zero h, eval_C] at het
        exact hP (by rw [eq_C_of_natDegree_eq_zero h, het, C_0])
      refine ⟨P.natDegree, Nat.pos_of_ne_zero hdeg, ?_⟩
      rw [het, norm_zero, coeff_taylor_natDegree]
      exact mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP)) (pow_pos hr _)
    have heval := (taylor_eval_sub t P b).trans hb
    rw [eval_eq_sum_range, Finset.sum_range_succ', taylor_coeff_zero, pow_zero, mul_one,
      add_eq_zero_iff_eq_neg] at heval
    obtain ⟨i, _, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le
      (Finset.range (taylor t P).natDegree)
      (fun i ↦ (taylor t P).coeff (i + 1) * (b - t) ^ (i + 1))
    rw [heval, norm_neg, norm_mul, norm_pow, norm_sub_rev b] at hi
    have hi' : (taylor t P).coeff (i + 1) ≠ 0 := by
      intro h
      rw [h, norm_zero, zero_mul] at hi
      exact not_lt_of_ge hi (norm_pos_iff.mpr het)
    exact ⟨i + 1, Nat.succ_pos i, hi.trans_lt <| mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hbt (norm_nonneg _) (Nat.succ_ne_zero _)) (norm_pos_iff.mpr hi')⟩
  · rintro ⟨n, _, hn⟩
    by_contra! ha
    exact not_lt_of_ge (coeff_le_of_avoid t hr.le P ha n) hn

/-- The Taylor-coefficient criterion for membership in the closed algebraic hull.
In particular, over a simple subfield this uses only polynomials in the generator
and the element to be tested, without any choice of roots. -/
theorem mem_closed_algebraic_iff (E : Subfield K) (t : K) :
    t ∈ closure {b : K | IsAlgebraic E b} ↔
    ∀ r : ℝ, 0 < r → ∃ P : E[X], P ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧
      ‖aeval t P‖ < ‖(taylor t (P.map (algebraMap E K))).coeff n‖ * r ^ n := by
  rw [Metric.mem_closure_iff]
  refine forall_congr' fun r ↦ forall_congr' fun hr ↦ ?_
  constructor
  · rintro ⟨b, ⟨P, hP, he⟩, hbt⟩
    refine ⟨P, hP, ?_⟩
    rw [← eval_map_algebraMap]
    exact (near_root_iff _ (Polynomial.map_ne_zero hP) t hr).mp
      ⟨b, by rwa [eval_map_algebraMap], by rwa [dist_eq_norm] at hbt⟩
  · rintro ⟨P, hP, h⟩
    rw [← eval_map_algebraMap] at h
    obtain ⟨b, hb, hbt⟩ := (near_root_iff _ (Polynomial.map_ne_zero hP) t hr).mpr h
    exact ⟨b, ⟨P, hP, by rwa [eval_map_algebraMap] at hb⟩, by rwa [dist_eq_norm]⟩

end ScottishBookTame
