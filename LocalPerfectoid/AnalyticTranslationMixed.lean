module

public import LocalPerfectoid.AnalyticTranslationRational
public import LocalPerfectoid.PerfectPolyCompletion
public import TauCeti.RingTheory.Huber.TensorProduct.Map.Basic
public import LocalPerfectoid.PerfectoidStable

/-!
# Problem 32 for polydiscs in all characteristics

The completion of the nonnegative rational-exponent polynomial algebra
is perfectoid. The continuous projection onto integral exponents
descends stable uniformity to the usual Tate algebra.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook
open TauCeti.Huber TauCeti.Perfectoid UniformSpace

local notation:max "Disc" σ:max A:max =>
  MvPowerSeries.IsRestricted.subring (R := A) (fun _ : σ => 1)

theorem stable_of_equiv {A D : Type*} [CommRing A] [CommRing D]
    [TopologicalSpace A] [TopologicalSpace D] [IsTopologicalRing A] [IsTopologicalRing D]
    [IsTateRing A] [IsTateRing D] (e : A ≃+* D) (he : Continuous e)
    (hi : Continuous e.symm) (hD : IsStablyUniform D) : IsStablyUniform A :=
  Summand.stablyUniform e.toRingHom e.symm.toRingHom.toAddMonoidHom (map_one e.symm)
    (fun a b => by simp) he hi

theorem bijective_nsmul_rat (σ : Type*) (p : ℕ) [Fact p.Prime] :
    Function.Bijective (fun m : σ →₀ ℚ≥0 => p • m) := by
  have hp : (p : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨?_,fun m => ⟨(p : ℚ≥0)⁻¹ • m, ?_⟩⟩
  · intro x y h
    apply Finsupp.ext; intro i
    have h' := DFunLike.congr_fun h i
    simpa only [Finsupp.smul_apply, nsmul_eq_mul, mul_right_inj' hp] using h'
  · ext i
    simp [nsmul_eq_mul, hp]

section
attribute [local instance] PerfectPoly.uniformSpace PerfectPoly.isUniformAddGroup
  PerfectPoly.isTopologicalRing PerfectPoly.isTateRing

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [IsTateRing A]

/-- Arbitrary characteristic, over a complete perfectoid Tate algebra. -/
theorem problem32_disc_all (σ : Type) (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A] :
    letI := disc_isTateRing (A := A) σ
    IsStablyUniform (Disc σ A) ∧ IsSheafyRing (Disc σ A) := by
  let _ := disc_isTateRing (A := A) σ
  have _ := IsPerfectoidTateRing.isUniform p (R := A)
  have _ := PerfectPoly.perfectoid A (σ →₀ ℚ≥0) p (bijective_nsmul_rat σ p)
  have _ := Step.stable p (Completion (AddMonoidAlgebra A (σ →₀ ℚ≥0)))
  obtain ⟨e,r,he,hr,h1,hl⟩ :=
    RationalExponents.exists_splitting (PerfectPoly.hasBasis A (σ →₀ ℚ≥0))
  have hs := Summand.stablyUniform e r h1 hl he hr
  exact ⟨hs,isSheafyRing_of_isStablyUniform⟩

end


section Comparison
variable {A : Type}
    [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]

private theorem tensor_stable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra K A] (n : ℕ)
    (hs : letI := disc_isTateRing (A := A) (Fin n)
          IsStablyUniform (Disc (Fin n) A)) :
    letI := tensorDiscAdic K A
    IsStablyUniform (CompletedTensor K A (restrictedMvPowerSeriesCompletion n K)) := by
  let _ := tensorDiscAdic K A
  let _ := disc_isTateRing (A := A) (Fin n)
  have hS : IsStablyUniform (restrictedMvPowerSeriesCompletion n A) :=
    stable_of_equiv restrictedMvPowerSeriesCompletionGaussEquiv
      continuous_restrictedMvPowerSeriesCompletionGaussEquiv
      continuous_restrictedMvPowerSeriesCompletionGaussEquiv_symm hs
  apply stable_of_equiv (CompletedTensor.comm K A _)
    (CompletedTensor.continuous_comm _ _ _) (by
      rw [CompletedTensor.comm_symm]
      exact CompletedTensor.continuous_comm _ _ _)
  let T : Fin n → Set K := fun _ => {1}
  have hT : IsWeightFamily T := isWeightFamily_one_weight
  apply stable_of_equiv (CompletedTensor.weightedRestrictedEquiv A hT)
    (CompletedTensor.continuous_weightedRestrictedEquiv _ _)
    (CompletedTensor.continuous_weightedRestrictedEquiv_symm _ _)
  have he : (fun i => algebraMap K A '' T i) = (fun _ : Fin n => ({1} : Set A)) := by
    ext; simp [T]
  suffices ∀ (U : Fin n → Set A) (hU : IsWeightFamily U),
      U = (fun _ : Fin n => ({1} : Set A)) →
      IsStablyUniform (Completion (weightedRestrictedSubring U hU)) from this _ _ he
  rintro _ _ rfl
  exact hS

theorem gaussDiscAdic (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (n : ℕ) :
    IsAdicHom (algebraMap K (Disc (Fin n) K)) :=
  IsAdicHom.of_isTateRing (continuous_algebraMap K _)

private theorem gauss_tensor_stable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra K A] (n : ℕ)
    (hs : letI := disc_isTateRing (A := A) (Fin n)
          IsStablyUniform (Disc (Fin n) A)) :
    letI := tensorDiscAdic K A
    letI := gaussDiscAdic K n
    IsStablyUniform (CompletedTensor K A (Disc (Fin n) K)) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K n
  let e : restrictedMvPowerSeriesCompletion n K ≃A[K] Disc (Fin n) K := {
    toAlgEquiv := restrictedMvPowerSeriesCompletionGaussAlgEquiv
    continuous_toFun := by
      change Continuous (restrictedMvPowerSeriesCompletionGaussAlgEquiv (n := n) (R := K))
      rw [coe_restrictedMvPowerSeriesCompletionGaussAlgEquiv]
      exact continuous_restrictedMvPowerSeriesCompletionGaussEquiv
    continuous_invFun := by
      change Continuous (restrictedMvPowerSeriesCompletionGaussAlgEquiv (n := n) (R := K)).symm
      rw [coe_restrictedMvPowerSeriesCompletionGaussAlgEquiv_symm]
      exact continuous_restrictedMvPowerSeriesCompletionGaussEquiv_symm }
  let f := CompletedTensor.congr (ContinuousAlgEquiv.refl K A) e.symm
  exact stable_of_equiv f.toAlgEquiv.toRingEquiv f.continuous f.symm.continuous
    (tensor_stable K n hs)

/-- The actual Huber completed tensor with a unit polydisc in every characteristic. -/
theorem problem32_polydisc_all (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra K A] (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A] (n : ℕ) :
    letI := tensorDiscAdic K A
    IsStablyUniform (CompletedTensor K A (restrictedMvPowerSeriesCompletion n K)) ∧
      IsSheafyRing (CompletedTensor K A (restrictedMvPowerSeriesCompletion n K)) := by
  let _ := tensorDiscAdic K A
  have hs := tensor_stable K n (problem32_disc_all (A := A) (Fin n) p).1
  exact ⟨hs,isSheafyRing_of_isStablyUniform⟩

/-- The same result using the Gauss-normed Tate algebra for the right tensor factor. -/
theorem problem32_gauss_all (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra K A] (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    (n : ℕ) :
    letI := tensorDiscAdic K A
    letI := gaussDiscAdic K n
    IsStablyUniform (CompletedTensor K A (Disc (Fin n) K)) ∧
      IsSheafyRing (CompletedTensor K A (Disc (Fin n) K)) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K n
  have hs := gauss_tensor_stable K n (problem32_disc_all (A := A) (Fin n) p).1
  exact ⟨hs,isSheafyRing_of_isStablyUniform⟩

end Comparison

end LocalPerfectoid.ScottishBook
