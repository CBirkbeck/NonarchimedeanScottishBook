module
public import LocalPerfectoid.Questions.Q25.AffineOpen
public import LocalPerfectoid.Questions.Q25.RefineTop

/-! # A rational subdomain of an analytic affinoid open -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open Huber.PairOfDefinition ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

set_option maxHeartbeats 1600000

/-- Realize a prescribed rational subdomain as an ambient affinoid open.
Sheafiness passes to the restriction, with no uniformity assumption. -/
theorem AffineOpen.restrict_rational {X : PreAdicSpace.{0}} (a : AffineOpen X)
    (U : Opens (spa a.S.plus)) (hU : U ∈ spaRationalOpens a.S.plus) :
    ∃ b : AffineOpen X, Set.range b.j.base = a.j.base '' (U : Set (spa a.S.plus)) := by
  obtain ⟨T,s,ht,rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hU
  let S := a.S
  let Q := a.Q
  let L := Localization.Away s
  let d := Q.hasDenominatorPower_of_isOpen_span T s L ht
  let := Q.locUniformSpace T s L d
  have := Q.isUniformAddGroup_locUniformSpace T s L d
  have := Q.isTopologicalRing_locUniformSpace T s L d
  have := Q.isTateRing_completion_locTopology_of_isTateRing T s L d
  let R := Q.rationalLocalizationPair S a.hQ T s L d
  let W := Q.completionLocalization T s L d
  have hW : W.ringOfDefinition ≤ R.plus :=
    Q.completionLocalization_ringOfDefinition_le_rationalLocalizationPair S a.hQ T s L d
  let e := restrictSpaBasicOpenIso Q S.plus T s L d
    S.isRingOfIntegralElements.isPowerBounded_of_mem a.hQ ht
  have hB : isSheafy (aff S Q a.hQ) :=
    (isSheafy_presentationLimitPreAdicSpace_iff _ _ _ _).mpr (a.hS.isSheaf Q a.hQ)
  have hC : isSheafy (aff R W hW) := by
    unfold aff R
    simp only [rationalLocalizationPair_plus]
    exact ObjectProperty.prop_of_iso PreAdicSpace.isSheafy e (isSheafy_restrict _ hB)
  have hs := (isSheafy_presentationLimitPreAdicSpace_iff _ _ _ _).mp hC
  let u := Q.toCompletionLocHom S a.hQ T s L d
  let w := presentationLimitPreAdicSpacePairComap Q W a.hQ hW hs u
  have hw : Set.range w.base = (spaBasicOpen S.plus T s : Set (spa S.plus)) := by
    unfold w
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact range_presentationLimitPreAdicSpaceComap_toCompletionLocHom_base Q a.hQ T s L d hs
  have hi : IsOpenImmersion w := by
    unfold w
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact isOpenImmersion_presentationLimitPreAdicSpaceComap_toCompletionLocHom
      Q a.hQ T s L d ht hs
  have hR : IsSheafyForEveryPresentation R.plus :=
    (isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf W).mpr
      ⟨R.isRingOfIntegralElements,hs⟩
  let b : AffineOpen X := {
    B := Completion L
    S := R
    hS := hR
    Q := W
    hQ := hW
    j := w ≫ a.j
    hj := inferInstance }
  refine ⟨b,?_⟩
  exact (Set.range_comp a.j.base w.base).trans (congrArg (Set.image a.j.base) hw)

end ScottishTwentyFive.Eventual.Rigid
end
