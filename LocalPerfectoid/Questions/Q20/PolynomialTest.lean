module
public import LocalPerfectoid.Questions.Q20.RootMono

/-! # Regular and nonunit monic evaluations after base change -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TensorProduct AddMonoidAlgebra Polynomial
open scoped Pointwise nonZeroDivisors

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000

variable {R : Type} [CommRing R] (π : R) {F : R[X]}
   (D : Type) [CommRing D] [Algebra R D]

theorem tensorPoly_eval (hd : IsNilpotent (algebraMap R D π)) (F : R[X]) :
    tensorPoly π D hd ((1:D) ⊗ₜ[R] (aeval (T π) F)) =
      aeval (single 1 1 : rootPoly D) (F.map (algebraMap R D)) := by
  let u := ((tensorPoly π D hd).toAlgHom.restrictScalars R).comp
    (Algebra.TensorProduct.includeRight : perfectPoly π →ₐ[R] D ⊗[R] perfectPoly π)
  have hu : u (T π) = single 1 1 := tensorPoly_T π D hd
  rw [aeval_map_algebraMap,← hu,aeval_algHom_apply]
  rfl

theorem T_regular (hF : F.Monic) (D : Type) [CommRing D] [Algebra R D]
    (hd : IsNilpotent (algebraMap R D π)) :
    IsRegular ((1:D) ⊗ₜ[R] (aeval (T π) F)) := by
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  apply mem_nonZeroDivisors_of_injective (tensorPoly π D hd).injective
  rw [tensorPoly_eval]
  exact isRegular_iff_mem_nonZeroDivisors.mp (rootPoly_monic_regular (hF.map _))

theorem T_nonunit (hF : F.Monic) (hf : 0 < F.natDegree)
    (D : Type) [CommRing D] [Nontrivial D] [Algebra R D]
    (hd : IsNilpotent (algebraMap R D π)) :
    ¬ IsUnit ((1:D) ⊗ₜ[R] (aeval (T π) F)) := by
  intro hu
  have he := hu.map (tensorPoly π D hd)
  rw [tensorPoly_eval] at he
  exact rootPoly_monic_nonunit (hF.map (algebraMap R D)) (by rw [hF.natDegree_map];exact hf) he

theorem one_tmul_eq_zero (a : D) :
    (1 : R ⧸ Ideal.span {π}) ⊗ₜ[R] a = 0 ↔ algebraMap R D π ∣ a := by
  rw [← (quotTensorEquivQuotSMul D (Ideal.span {π})).map_eq_zero_iff,
    quotTensorEquivQuotSMul_mk_one_tmul,Submodule.Quotient.mk_eq_zero,
    Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, Algebra.smul_def,dvd_def,eq_comm]

theorem T_dvd (hF : F.Monic) (a : perfectPoly π)
    (ha : algebraMap R (perfectPoly π) π ∣ aeval (T π) F * a) :
    algebraMap R (perfectPoly π) π ∣ a := by
  let Q := R ⧸ Ideal.span {π}
  have hπ : IsNilpotent (algebraMap R Q π) := by
    have h : algebraMap R Q π = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    exact ⟨1,by rw [pow_one,h]⟩
  apply (one_tmul_eq_zero π _ a).mp
  apply mem_nonZeroDivisors_iff_left.mp
    (isRegular_iff_mem_nonZeroDivisors.mp (T_regular π hF Q hπ))
  rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  exact (one_tmul_eq_zero π _ _).mpr ha

end ScottishTwenty.Purity
end
