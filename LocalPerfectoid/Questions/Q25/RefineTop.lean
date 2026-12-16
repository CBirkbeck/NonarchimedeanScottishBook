module
public import LocalPerfectoid.Questions.Q25.TildeCriterion

/-! # Rational refinement with dense fractions on actual global sections -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

set_option maxHeartbeats 1800000

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

open ScottishTwentyOne.Tilde

def FractionDense {X Y : PreAdicSpace.{0}} (u : X ⟶ Y) : Prop :=
  Dense {x : SpaceSections X | ∃ a b : SpaceSections Y,
    IsUnit (u.appTop b) ∧ x * u.appTop b = u.appTop a}

include hS in
theorem refine_top (y : spa S.plus) (O : Opens (spa S.plus)) (hy : y ∈ O) :
    ∃ (C : Type) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
      (_ : IsTopologicalRing C) (_ : IsTateRing C) (_ : CompleteSpace C) (_ : T2Space C)
      (R : Pair C) (_ : IsSheafyForEveryPresentation R.plus)
      (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
      (w : aff R W hW ⟶ aff S Q hQ),
      IsOpenImmersion w ∧ y ∈ Set.range w.base ∧ Set.range w.base ⊆ (O : Set (spa S.plus)) ∧
      (∀ (p : ℕ) [Fact p.Prime], IsPerfectoidTateRing p B → IsPerfectoidTateRing p C) ∧
      FractionDense w := by
  obtain ⟨t,ht,hy',ht'⟩ := exists_presentation_mem_spaBasicOpen_le Q hy
  let c : RationalChart B := ⟨t.den,t.num,IsTateRing.eq_top_of_isOpen ht⟩
  let L := Localization.Away t.den
  let d := t.hasDenominatorPower
  let := Q.locUniformSpace t.num t.den L d
  have := Q.isUniformAddGroup_locUniformSpace t.num t.den L d
  have := Q.isTopologicalRing_locUniformSpace t.num t.den L d
  have := Q.isTateRing_completion_locTopology_of_isTateRing t.num t.den L d
  let R := Q.rationalLocalizationPair S hQ t.num t.den L d
  let W := Q.completionLocalization t.num t.den L d
  have hW : W.ringOfDefinition ≤ R.plus :=
    Q.completionLocalization_ringOfDefinition_le_rationalLocalizationPair S hQ t.num t.den L d
  let e := restrictSpaBasicOpenIso Q S.plus t.num t.den L d
      S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ht
  have hB : isSheafy (aff S Q hQ) :=
    (isSheafy_presentationLimitPreAdicSpace_iff _ _ _ _).mpr (hS.isSheaf Q hQ)
  have hC : isSheafy (aff R W hW) := by
    unfold aff R
    simp only [rationalLocalizationPair_plus]
    exact ObjectProperty.prop_of_iso PreAdicSpace.isSheafy e (isSheafy_restrict _ hB)
  have hs := (isSheafy_presentationLimitPreAdicSpace_iff _ _ _ _).mp hC
  let u := Q.toCompletionLocHom S hQ t.num t.den L d
  let w := presentationLimitPreAdicSpacePairComap Q W hQ hW hs u
  have hw : Set.range w.base = (spaBasicOpen S.plus t.num t.den : Set (spa S.plus)) := by
    unfold w
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact range_presentationLimitPreAdicSpaceComap_toCompletionLocHom_base Q hQ t.num t.den L d hs
  have hR : IsSheafyForEveryPresentation R.plus :=
    (isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf W).mpr
      ⟨R.isRingOfIntegralElements,hs⟩
  refine ⟨Completion L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,R,hR,W,hW,w,?_,hw.symm ▸ hy',hw.symm ▸ ht',?_,?_⟩
  · unfold w
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact isOpenImmersion_presentationLimitPreAdicSpaceComap_toCompletionLocHom
      Q hQ t.num t.den L d ht hs
  · intro p _ _
    exact rational p c Q
  · let I := presentationLimitPreAdicSpaceTopIso W R.plus
      R.isRingOfIntegralElements.isPowerBounded_of_mem hW
    let J := presentationLimitPreAdicSpaceTopIso Q S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hQ
    have hI : Surjective I.inv.val :=
      fun a ↦ ⟨I.hom.val a,presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply _ _ _ _ _⟩
    have hJ (a : B) : I.inv.val ((algebraMap B L a : L) : Completion L) =
        w.appTop (J.inv.val a) := by
      have e' := RingHom.congr_fun (presentationLimitAppTop_pairComap Q W S R hQ hW hs u) a
      rw [presentationLimitAppTop_eq_appTop_comp,RingHom.comp_apply,RingHom.comp_apply] at e'
      unfold u at e'
      rw [toRingHom_toCompletionLocHom,toCompletionLoc_apply] at e'
      exact e'.symm
    obtain ⟨hu,hd⟩ := fractions_completion (s := t.den) (S := L) I.inv.val I.inv.property
      hI (w.appTop.comp J.inv.val) hJ
    apply hd.mono
    rintro x ⟨n,a,hx⟩
    refine ⟨J.inv.val a,J.inv.val t.den ^ n,?_,?_⟩
    · rw [map_pow]
      exact hu.pow n
    · rw [map_pow]
      exact hx

end ScottishTwentyFive.Eventual.Rigid
end
