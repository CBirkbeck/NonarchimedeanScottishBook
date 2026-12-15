module
public import LocalPerfectoid.Questions.Q25.TraceDescent
public import TauCeti.RingTheory.Affinoid.Restricted

/-! # Spectral seminorms of finite scalar extensions on geometric points -/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TensorProduct Scalar

variable {K C A B : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField C] [NormedAlgebra K C] [IsUltrametricDist C] [CompleteSpace C]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra C B] [Algebra K B] [IsScalarTower K C B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra C B)
    (q : A →ₐ[K] B) (L : IntermediateField K C)

/-- The map on a finite stage induced by the chosen structure map. -/
def stage : L ⊗[K] A →ₐ[K] B :=
  Algebra.TensorProduct.lift
    (((Algebra.ofId C B).restrictScalars K).comp L.val) q (fun _ _ ↦ Commute.all _ _)

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist C] [CompleteSpace C] in
theorem stage_tmul (l : L) (a : A) :
    stage q L (l ⊗ₜ[K] a) = algebraMap C B (l:C) * q a :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist C] [CompleteSpace C] in
theorem stage_embed (a : A) : stage q L (embed L a) = q a := by
  rw [embed, Algebra.TensorProduct.includeRight_apply, stage_tmul,
    IntermediateField.coe_one, map_one, one_mul]

variable [IsAlgClosed C] [FiniteDimensional K L]

omit [IsUltrametricDist C] [CompleteSpace C] [FiniteDimensional K L] in
theorem geometric_point {D : Type} [CommRing D] [Algebra K D] [Algebra L D]
    [IsScalarTower K L D] (hD : IsAffinoidAlgebra K D) (m : MaximalSpectrum D) :
    ∃ x : D →ₐ[L] C, ∀ u, ‖x u‖ = pointNorm K m u := by
  let E := D ⧸ m.asIdeal
  let := Ideal.Quotient.field m.asIdeal
  have : FiniteDimensional K E := hD.finite_quotient_of_isMaximal m.asIdeal
  have : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite K L E
  let e : E →ₐ[L] C := IsAlgClosed.lift
  let eK := e.restrictScalars K
  let := NormedField.induced E C eK eK.injective
  let : NormedAlgebra K E :=
    { (inferInstance : Algebra K E) with
      norm_smul_le := fun r x ↦ by
        change ‖eK (r • x)‖ ≤ ‖r‖ * ‖eK x‖
        rw [map_smul, norm_smul] }
  refine ⟨e.comp (Ideal.Quotient.mkₐ L m.asIdeal), fun u ↦ ?_⟩
  rw [pointNorm_eq_spectralNorm (ψ := Ideal.Quotient.mkₐ K m.asIdeal)
    (fun _ h ↦ RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr h))]
  exact NormedAlgebra.norm_eq_spectralNorm K (Ideal.Quotient.mk m.asIdeal u)

include hA hB in
set_option maxHeartbeats 900000 in
/-- It suffices to extend contractive geometric characters. -/
theorem stage_le
    (h : ∀ x : A →ₐ[K] C, (∀ a, ‖x a‖ ≤ supSeminorm K a) →
      ∃ y : B →ₐ[C] C, ∀ a, y (q a) = x a)
    (u : L ⊗[K] A) : supSeminorm K u ≤ supSeminorm C (stage q L u) := by
  apply supSeminorm_le (supSeminorm_nonneg _)
  intro m
  have hD := hA.of_algHom_finite (embed L) (Scalar.finite L)
  obtain ⟨x,hx⟩ := geometric_point L hD m
  let χ := (x.restrictScalars K).comp (embed L)
  have hχ (a : A) : ‖χ a‖ ≤ supSeminorm K a :=
    (hx (embed L a)).le.trans ((hD.pointNorm_le_supSeminorm m _).trans
      (hA.supSeminorm_map_le hD (embed L) _))
  obtain ⟨y,hy⟩ := h χ hχ
  have he (v : L ⊗[K] A) : y (stage q L v) = x v := by
    induction v using TensorProduct.inductionOn with
    | tmul l a =>
      rw [stage_tmul, map_mul, hy, y.commutes]
      change (l:C) * x (embed L a) = _
      rw [← show l • embed L a = l ⊗ₜ[K] a by
        rw [embed, Algebra.TensorProduct.includeRight_apply, smul_tmul', smul_eq_mul, mul_one],
        map_smul]
      rfl
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  have hle := hB.supSeminorm_map_le isAffinoidAlgebra_self y (stage q L u)
  rw [← hx, ← he]
  exact (show ‖y (stage q L u)‖ = supSeminorm C (y (stage q L u)) from
    (supSeminorm_algebraMap (K := C) (A := C) (y (stage q L u))).symm).le.trans hle

end ScottishTwentyFive.Eventual.Geometric
end
