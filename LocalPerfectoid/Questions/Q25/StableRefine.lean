module
public import LocalPerfectoid.Questions.Q25.ClosedFractions
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StableUniform
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation

/-! # Density on rational refinements -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

open ScottishTwentyOne.Tilde

theorem stable_refinement [IsStablyUniform B] (y : spa S.plus) (O : Opens (spa S.plus))
    (hy : y ∈ O) :
    ∃ (C : Type) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
      (_ : IsTopologicalRing C) (_ : IsTateRing C) (_ : CompleteSpace C) (_ : T2Space C)
      (_ : IsUniform C) (R : Pair C) (_ : IsSheafyForEveryPresentation R.plus)
      (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
      (w : aff R W hW ⟶ aff S Q hQ),
      IsOpenImmersion w ∧ y ∈ Set.range w.base ∧ Set.range w.base ⊆ (O : Set (spa S.plus)) ∧
      let v := (presentationLimitHomPairHom Q W S R hQ hW w).toRingHom
      Dense {x : C | ∃ a b : B, IsUnit (v b) ∧ x * v b = v a} := by
  obtain ⟨t, ht, hy', ht'⟩ := exists_presentation_mem_spaBasicOpen_le Q hy
  let L := Localization.Away t.den
  let d := t.hasDenominatorPower
  let := Q.locUniformSpace t.num t.den L d
  have := Q.isUniformAddGroup_locUniformSpace t.num t.den L d
  have := Q.isTopologicalRing_locUniformSpace t.num t.den L d
  have := Q.isTateRing_completion_locTopology_of_isTateRing t.num t.den L d
  have := Q.isStablyUniform_completion_locTopology t.num t.den L d ht
  let R := Q.rationalLocalizationPair S hQ t.num t.den L d
  let W := Q.completionLocalization t.num t.den L d
  have hW : W.ringOfDefinition ≤ R.plus :=
    Q.completionLocalization_ringOfDefinition_le_rationalLocalizationPair S hQ t.num t.den L d
  have hR := isSheafyForEveryPresentation_of_isStablyUniform R.isRingOfIntegralElements
  let u := Q.toCompletionLocHom S hQ t.num t.den L d
  have hs := hR.isSheaf W hW
  let w := presentationLimitPreAdicSpacePairComap Q W hQ hW hs u
  have hw : Set.range w.base = (spaBasicOpen S.plus t.num t.den : Set (spa S.plus)) := by
    unfold w
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact range_presentationLimitPreAdicSpaceComap_toCompletionLocHom_base Q hQ t.num t.den L d hs
  have hC : IsUniform (Completion L) :=
    IsStablyUniform.isUniform_rationalLocalization Q t.num t.den ht
  refine ⟨Completion L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hC, R, hR, W, hW, w, ?_, hw.symm ▸ hy', hw.symm ▸ ht', ?_⟩
  · unfold w
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact isOpenImmersion_presentationLimitPreAdicSpaceComap_toCompletionLocHom
      Q hQ t.num t.den L d ht hs
  · unfold w
    rw [presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap]
    let v := Q.toCompletionLoc t.num t.den L d
    obtain ⟨hu, hd⟩ := fractions_completion (s := t.den) (S := L) (RingHom.id _)
      continuous_id surjective_id v
        (fun a ↦ by rw [RingHom.id_apply]; exact (Q.toCompletionLoc_apply _ _ _ _ _).symm)
    unfold u
    rw [toRingHom_toCompletionLocHom]
    apply hd.mono
    rintro x ⟨n, a, hx⟩
    refine ⟨a, t.den ^ n, ?_, ?_⟩
    · rw [map_pow]
      exact hu.pow n
    · rw [map_pow]
      exact hx

end ScottishTwentyFive.Eventual.Rigid
end
