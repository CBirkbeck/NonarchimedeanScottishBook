module

public import LocalPerfectoid.Questions.Q25.GaussProduct
public import LocalPerfectoid.Questions.Q25.GaussDense

/-! # Descending orthonormal bases along a dense extension of fields -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Module TensorProduct TauCeti

variable {F K L : Type} [NormedField F] [NormedField K] [NormedAlgebra F K]
    [IsUltrametricDist K] [CompleteSpace K] [Field L] [Algebra F L] [Module.Finite F L]
    (hd : DenseRange (algebraMap F K)) (h : Orthonormal K)

include hd h in
theorem descend_product {I : Type} [Fintype I] {E : I → Type}
    [∀ i, NormedField (E i)] [∀ i, NormedAlgebra K (E i)] [∀ i, Module.Finite K (E i)]
    [∀ i, IsUltrametricDist (E i)] (e : K ⊗[F] L ≃ₐ[K] (∀ i, E i)) :
    ∃ z : Fin (finrank F L) → L, (∀ i, spectralNorm F L (z i) = 1) ∧
      ∀ a : Fin (finrank F L) → F, ∀ i, ‖a i‖ ≤
        spectralNorm F L (∑ j, algebraMap F L (a j) * z j) := by
  have : IsUltrametricDist (∀ i, E i) := pi_ultra
  have hv (x : L) : spectralNorm F L x = ‖e (1 ⊗ₜ[F] x)‖ := by
    refine le_antisymm (component_bound e x _ (norm_nonneg _) (fun i ↦ ?_))
      ((pi_norm_le_iff_of_nonneg (spectralNorm_nonneg _)).mpr (fun i ↦ ?_))
    · rw [← TauCeti.norm_eq_spectralNorm K (Algebra.IsAlgebraic.isAlgebraic _)]
      exact norm_le_pi_norm _ _
    · rw [TauCeti.norm_eq_spectralNorm K (Algebra.IsAlgebraic.isAlgebraic _)]
      exact component_le e x i
  obtain ⟨v, hv₁, hv₂⟩ := pi_basis h (finrank F L)
    (e.toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange)
  choose z hz using fun i ↦ dense_tmul e hd (v i) (1 / 2) (by norm_num)
  obtain ⟨hu, hl⟩ := perturb hv₁ hv₂ hz
  refine ⟨z, fun i ↦ (hv _).trans (hu i), fun a i ↦ ?_⟩
  have H := hl (fun j ↦ algebraMap F K (a j)) i
  rw [norm_algebraMap'] at H
  rw [hv]
  simp only [← Algebra.smul_def, TensorProduct.tmul_sum, map_sum, scalar_tmul]
  exact H

include hd h in
/-- Dense descent for all finite separable extensions. The base-changed
algebra can split into several fields, even if L is a field. -/
theorem descend_separable [Algebra.IsSeparable F L] :
    ∃ z : Fin (finrank F L) → L, (∀ i, spectralNorm F L (z i) = 1) ∧
      ∀ a : Fin (finrank F L) → F, ∀ i, ‖a i‖ ≤
        spectralNorm F L (∑ j, algebraMap F L (a j) * z j) := by
  classical
  let R := K ⊗[F] L
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  have : IsArtinianRing R := .of_finite K R
  have : IsReduced R := Algebra.FormallyUnramified.isReduced_of_field K R
  let I := MaximalSpectrum R
  let E (i : I) := R ⧸ i.asIdeal
  let _ : Fintype I := Fintype.ofFinite _
  let _ (i : I) : Field (E i) := Ideal.Quotient.field i.asIdeal
  let _ (i : I) : NormedField (E i) := TauCeti.spectralNormedField K (E i)
  let _ (i : I) : NormedAlgebra K (E i) := TauCeti.spectralNormedAlgebra K (E i)
  have (i : I) : IsUltrametricDist (E i) :=
    TauCeti.isUltrametricDist_spectralNormedField K (E i)
  exact descend_product hd h (E := E) ((IsArtinianRing.equivPi R).restrictScalars K)

include hd h in
theorem descend_orthonormal [PerfectField F] : Orthonormal F := by
  intro L _ _ _
  exact descend_separable hd h

end ScottishTwentyFive.Eventual.Stable
end
