module

public import LocalPerfectoid.Questions.Q25.GaussUnit
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Etale.Field
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-! # Recovering the spectral norm from the factors of a scalar extension -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Polynomial TensorProduct

variable {F K L I : Type} [NormedField F] [NormedField K] [NormedAlgebra F K]
    [IsUltrametricDist K] [Field L] [Algebra F L] [Module.Finite F L]
    {E : I → Type} [∀ i, Field (E i)] [∀ i, Algebra K (E i)] [∀ i, Module.Finite K (E i)]
    (e : K ⊗[F] L ≃ₐ[K] (∀ i, E i))

/-- Every component norm is dominated by the spectral norm, including when
the ground field is incomplete. -/
theorem component_le (x : L) (i : I) :
    spectralNorm K (E i) (e (1 ⊗ₜ[F] x) i) ≤ spectralNorm F L x := by
  let P := minpoly F x
  have hm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  change _ ≤ spectralValue P
  rw [← (algebraMap F K).spectralValue_map_of_norm_eq
    (norm_algebraMap' K)]
  refine norm_root_le_spectralValue (f := spectralAlgNorm K (E i)) spectralAlgNorm_isPowMul
    isNonarchimedean_spectralNorm (hm.map _) ?_
  let f := (Pi.evalAlgHom K E i).comp e.toAlgHom
  change aeval (f (1 ⊗ₜ[F] x)) _ = 0
  rw [aeval_algHom_apply f, aeval_map_algebraMap]
  change f (aeval ((Algebra.TensorProduct.includeRight : L →ₐ[F] K ⊗[F] L) x) P) = 0
  rw [aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]

/-- Every conjugate over the original field is killed by the minimal
polynomial of at least one component. -/
theorem component_bound [Fintype I] (x : L) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, spectralNorm K (E i) (e (1 ⊗ₜ[F] x) i) ≤ r) :
    spectralNorm F L x ≤ r := by
  classical
  let C' := AlgebraicClosure K
  let P := (minpoly F x).map (algebraMap F K)
  have hm : P.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  let Q := P.map (algebraMap K C')
  have he : mapAlg K C' P = (Q.roots.map (fun a ↦ X - C a)).prod := by
    rw [mapAlg_eq_map]
    have H := (IsAlgClosed.splits Q).eq_prod_roots
    rwa [show Q.leadingCoeff = 1 from hm.map _, map_one, one_mul] at H
  rw [spectralNorm, ← (algebraMap F K).spectralValue_map_of_norm_eq (norm_algebraMap' K),
    ← max_norm_root_eq_spectralValue (f := spectralAlgNorm K C') spectralAlgNorm_isPowMul
      isNonarchimedean_spectralNorm spectralAlgNorm_one P Q.roots he]
  apply ciSup_le
  intro y
  split_ifs with hy
  · have hy' := aeval_root_of_mapAlg_eq_multiset_prod_X_sub_C Q.roots hy he
    unfold P at hy'
    rw [aeval_map_algebraMap] at hy'
    obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun z ↦ ⟨Algebra.IsIntegral.isIntegral z, IsAlgClosed.splits _⟩) hy'
    let ψ : K ⊗[F] L →ₐ[K] C' :=
      Algebra.TensorProduct.lift (Algebra.ofId K C') φ (fun _ _ ↦ Commute.all _ _)
    let t := (1 : K) ⊗ₜ[F] x
    let m (i : I) := minpoly K (e t i)
    have hz : ∏ i, aeval t (m i) = 0 := by
      apply e.injective
      ext i
      let g := Pi.evalAlgHom K E i
      change g (e _) = g (e _)
      rw [map_zero, map_zero, map_prod, map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [← aeval_algHom_apply e, ← aeval_algHom_apply g]
      exact minpoly.aeval _ _
    have ht : ψ t = y := by simp [ψ, t, Algebra.TensorProduct.lift_tmul, hφ]
    have hz' := congrArg ψ hz
    rw [map_prod, map_zero] at hz'
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz'
    rw [← aeval_algHom_apply ψ, ht] at hi
    exact (norm_root_le_spectralValue spectralAlgNorm_isPowMul isNonarchimedean_spectralNorm
      (minpoly.monic (Algebra.IsIntegral.isIntegral (e t i))) hi).trans (h i)
  · exact hr

end ScottishTwentyFive.Eventual.Stable
end
