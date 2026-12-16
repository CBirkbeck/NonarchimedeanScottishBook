module
public import LocalPerfectoid.Questions.Q20.TensorPoly
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! # Leading coefficients of monic evaluations in nilpotent fibres -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TensorProduct AddMonoidAlgebra Polynomial

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 260000

variable {D : Type} [CommRing D] {F : D[X]}

theorem leading_eval (hF : F.Monic) (x : rootPoly D) (hx : x ≠ 0) :
    ∃ m : ℚ≥0, (aeval (single 1 1 : rootPoly D) F * x).coeff (F.natDegree+m) ≠ 0 := by
  have hs := Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hx)
  let m := x.coeff.support.max' hs
  have hm := Finset.max'_mem _ hs
  refine ⟨m,?_⟩
  rw [aeval_def,eval₂_eq_sum_range, Finset.sum_mul, Finset.sum_range_succ,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_zero (fun i hi ↦ ?_)]
  · simp only [zero_add,hF.coeff_natDegree,map_one,one_mul,single_pow,nsmul_eq_mul,mul_one,
      one_pow,coeff_single_mul_add]
    exact Finsupp.mem_support_iff.mp hm
  have hil : (i:ℚ≥0) < (F.natDegree:ℚ≥0) := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
  obtain ⟨d,hd,he⟩ := exists_pos_add_of_lt hil
  have hmi : x.coeff (d+m) = 0 := by
    by_contra h
    have hh : d+m ≤ m := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr h)
    exact (not_lt_of_ge hh) (lt_add_of_pos_left m hd)
  rw [single_pow,nsmul_eq_mul,mul_one,mul_assoc]
  change (single 0 (F.coeff i) * (single (i:ℚ≥0) ((1:D)^i) * x)).coeff _ = _
  rw [coeff_single_zero_mul,← he,add_assoc,coeff_single_mul_add,hmi,mul_zero,mul_zero]

theorem rootPoly_monic_regular (hF : F.Monic) :
    IsRegular (aeval (single 1 1 : rootPoly D) F) := by
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  by_contra h
  obtain ⟨m,hm⟩ := leading_eval hF x h
  rw [hx] at hm
  exact hm rfl

theorem rootPoly_monic_nonunit [Nontrivial D] (hF : F.Monic) (hf : 0 < F.natDegree) :
    ¬ IsUnit (aeval (single 1 1 : rootPoly D) F) := by
  intro hu
  obtain ⟨x,hx⟩ := hu.exists_right_inv
  obtain ⟨m,hm⟩ := leading_eval hF x (right_ne_zero_of_mul_eq_one hx)
  have he : 0 < (F.natDegree : ℚ≥0) + m :=
    add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hf) (show 0 ≤ m from zero_le)
  rw [hx] at hm
  exact hm (by simp [AddMonoidAlgebra.one_def,he.ne'])

end ScottishTwenty.Purity
end
