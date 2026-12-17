module

public import LocalPerfectoid.Questions.Q09.NineComplete
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StableUniform
public import LocalPerfectoid.Shared.NineQuestion

@[expose] public section
noncomputable section
namespace ScottishNine.Analytic
open TauCeti.Huber TauCeti.Huber.PairOfDefinition Topology Filter UniformSpace
open TauCeti.ValuationSpectrum ScottishBookQuestions LocalPerfectoid.IntegralChoice
open scoped Pointwise
attribute [local instance] Classical.decEq

/-! # Rational uniformity on Huber rings

Adapted from Tau Ceti's StableUniform theorems for Tate rings
(copyright 2026 The Tau Ceti contributors, Apache 2.0). -/

open CategoryTheory

universe u
variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

/-- Uniformity on all completed rational charts persists on each chart. -/
theorem charts (P : PairOfDefinition A) (h : UniformCharts P)
    (T : Finset A) (s : A) (S : Type u) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    UniformCharts (completionLocalization P T s S hden) := by
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_completion_locTopology P T s S hden
  have hb ⦃a : A⦄ : a ∈ powerBoundedSubring A → IsPowerBounded a := mem_powerBoundedSubring.mp
  have hi := P.isRingOfIntegralElements_completedPlusSubring _ (fun _ hj =>
    mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent
      (P.isTopologicallyNilpotent_of_mem_idealOfDefinition hj))) hb T s S hden
  refine (uniform_iff _ hi).mp fun W hW => ?_
  obtain ⟨V, hV, hVT, rfl⟩ := exists_mem_spaRationalOpens_locOpensComap_eq P _ T s S hden hT W hW
  have hv := (uniform_iff P (isRingOfIntegralElements_powerBoundedSubring A)).mpr h V hV
  rw [presentationLimitPresheaf_obj] at hv ⊢
  exact (Iso.isUniform_iff <| TauCeti.TopCommRingCat.isCompleteSeparated.ι.mapIso <|
    presentationLimitLocIso P _ T s S hden hb hT V hV hVT).mp hv

/-- The trivial chart recovers the base when it is complete and Hausdorff. -/
theorem uniform {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [CompleteSpace D] [T0Space D] [IsHuberRing D]
    {P : PairOfDefinition D} (h : UniformCharts P) : IsUniform D := by
  let T : Finset D := {1}
  have hT : IsOpen (Ideal.span (T : Set D) : Set D) := by
    simp [T]
  let S := Localization.Away (1 : D)
  let hden := P.hasDenominatorPower_of_isOpen_span T 1 S hT
  let _ := P.locUniformSpace T 1 S hden
  have _ := P.isUniformAddGroup_locUniformSpace T 1 S hden
  have _ := P.isTopologicalRing_locUniformSpace T 1 S hden
  have hloc : IsUniform (UniformSpace.Completion S) :=
    by
      have hc : IsUniform (P.completionLocObj T 1 S hden) := h T 1 hT
      rw [P.completionLocObj_obj] at hc
      exact hc
  have hTpb : ∀ t ∈ T, IsPowerBounded t := by
    simp [T]
  let e : D ≃+* UniformSpace.Completion S :=
    P.toCompletionLocEquivDenomOne T hTpb S
  have he : Continuous e := by
    exact (P.continuous_toCompletionLoc T 1 S
      (P.hasDenominatorPower_denom_one T S)).congr fun a ↦
        (P.toCompletionLocEquivDenomOne_apply T hTpb S a).symm
  have he' : Continuous e.symm := by
    simpa only [e] using
      P.continuous_toCompletionLocEquivDenomOne_symm T hTpb S
  exact (isUniform_iff_of_ringEquiv e he he').mpr hloc

end ScottishNine.Analytic
end
