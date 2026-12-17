module

public import LocalPerfectoid.Questions.Q33.RootGauss

/-! # Multiplication estimates in the root tower -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Roots
open IsUltrametricDist
variable (p : ℕ) [hp : Fact p.Prime] (A : Type) [NormedCommRing A]

omit hp in
theorem norm_mul_p_pow_le (a : A) (n : ℕ) :
    ‖a * (p : A) ^ n‖ ≤ ‖a‖ * ‖(p : A)‖ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

variable [IsUltrametricDist A] (h : 0 < ‖(p : A)‖)
include h

omit [IsUltrametricDist A] in
theorem gauss_mul_mono (a b : A) (r s : Index p) :
    gauss p A ((a • powerBasis p A r) * (b • powerBasis p A s)) ≤
      (‖a‖ * ‖(p : A)‖ ^ r.val) * (‖b‖ * ‖(p : A)‖ ^ s.val) := by
  rw [smul_mul_smul_comm, powerBasis_mul, smul_smul, gauss_mono, mul_mul_mul_comm ‖a‖,
    ← Real.rpow_add h, ← combine_val, Real.rpow_add h, Real.rpow_natCast,
    mul_comm (‖(p : A)‖ ^ (combine r s).val), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((norm_mul_p_pow_le p A _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (pow_nonneg h.le _)))
    (Real.rpow_nonneg h.le _)

theorem gauss_mul (x y : D0 p A) :
    gauss p A (x * y) ≤ gauss p A x * gauss p A y := by
  have hn := mul_nonneg (gauss_nonneg p A x) (gauss_nonneg p A y)
  conv_lhs => rw [← expand p A x, Finset.sum_mul]
  refine gauss_sum p A _ _ hn fun r _ ↦ ?_
  conv_lhs => rw [← expand p A y, Finset.mul_sum]
  refine gauss_sum p A _ _ hn fun s _ ↦ ?_
  exact (gauss_mul_mono p A h _ _ _ _).trans (mul_le_mul (term_le p A x r)
    (term_le p A y s) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg h.le _))
    (gauss_nonneg p A x))

def ringNorm : RingNorm (D0 p A) where
  toFun := gauss p A
  map_zero' := gauss_zero p A
  eq_zero_of_map_eq_zero' x hx := by
    apply (powerBasis p A).repr.injective
    ext r
    rw [map_zero, Finsupp.zero_apply]
    have hr := term_le p A x r
    rw [hx] at hr
    exact norm_eq_zero.mp ((nonpos_of_mul_nonpos_left hr
      (Real.rpow_pos_of_pos h _)).antisymm (norm_nonneg _))
  mul_le' := gauss_mul p A h
  add_le' x y := (gauss_add p A x y).trans (max_le (le_add_of_nonneg_right (gauss_nonneg p A y))
    (le_add_of_nonneg_left (gauss_nonneg p A x)))
  neg' x := by
    have he (y : D0 p A) : gauss p A (-y) ≤ gauss p A y := by
      obtain ⟨i, hi⟩ := attains p A (-y)
      rw [hi, map_neg, Finsupp.neg_apply, norm_neg]
      exact term_le p A y i
    exact (he x).antisymm (by simpa using he (-x))

@[instance_reducible] def normed : NormedCommRing (D0 p A) :=
  { (ringNorm p A h).toNormedRing with mul_comm := mul_comm }

theorem ultra : letI := normed p A h; IsUltrametricDist (D0 p A) := by
  let := normed p A h
  exact isUltrametricDist_of_isNonarchimedean_norm (gauss_add p A)

theorem norm_eq (x : D0 p A) : letI := normed p A h; ‖x‖ = gauss p A x := rfl

theorem norm_one_class [NormOneClass A] : letI := normed p A h; NormOneClass (D0 p A) := by
  let := normed p A h
  exact ⟨by rw [norm_eq]; simpa only [map_one, norm_one] using gauss_algebraMap p A 1⟩

end ScottishThirtyThree.Roots
end
