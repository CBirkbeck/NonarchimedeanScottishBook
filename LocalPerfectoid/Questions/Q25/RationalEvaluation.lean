module
public import LocalPerfectoid.Questions.Q25.ModelResidue
public import LocalPerfectoid.Questions.Q26.Challenge
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.PairEquiv
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.RationalOpen

/-! # Evaluation at a point through rational open immersions -/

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


abbrev aff := presentationLimitPreAdicSpace Q S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hQ

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
private theorem extend_y (y : spa S.plus) (c : RationalChart B)
    (hy : y ∈ spaBasicOpen S.plus c.nums c.den) :
    ∃ g : c.model Q →+* (residueFieldValuation y.val).Completion, Continuous g ∧
      g.comp (c.ι Q) = residueFieldCompletionMap y.val := by
  let H := (residueFieldValuation y.val).Completion
  let r := residueFieldCompletionMap y.val
  have hcont := ((mem_spa_iff _ _).mp y.property).1
  let _ := (isAnalyticPoint_of_isTateRing y.val).isTateRing_residueFieldCompletion hcont
  have hr : Continuous r := continuous_residueFieldCompletionMap hcont
  obtain ⟨_,hle,hne⟩ := (mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp hy)
  have hv : Valued.v (r c.den) ≠ 0 := by
    rw [valued_residueFieldCompletionMap]
    exact fun h ↦ hne ((valuation_le_iff _ _ _).mp (by simp [h]))
  have hu := isUnit_iff_ne_zero.mpr ((Valued.v (R := H)).ne_zero_iff.mp hv)
  apply c.extend Q r hr hu
  intro x hx
  apply (isBounded_valuationSubring H).isPowerBounded_of_mem
  apply ((Valued.v (R := H)).mem_valuationSubring_iff _).mpr
  apply (mul_le_mul_iff_left₀ (pos_of_ne_zero hv)).mp
  rw [one_mul,←map_mul,mul_assoc,hu.val_inv_mul,mul_one,
    valued_residueFieldCompletionMap,valued_residueFieldCompletionMap]
  exact (valuation_le_iff _ _ _).mpr (hle _ hx)

include hS in
/-- In a sheafy analytic chart, a rational refinement at any (possibly
higher-rank) point admits continuous evaluation in its completed residue
field, and preserves perfectoidness of the ambient affinoid. -/
theorem rational_at (y : spa S.plus) (O : Opens (spa S.plus)) (hy : y ∈ O) :
    ∃ (C : Type) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
      (_ : IsTopologicalRing C) (_ : IsTateRing C) (_ : CompleteSpace C) (_ : T2Space C)
      (R : Pair C) (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
      (w : aff R W hW ⟶ aff S Q hQ),
      IsOpenImmersion w ∧ y ∈ Set.range w.base ∧ Set.range w.base ⊆ (O : Set (spa S.plus)) ∧
      (∀ (p : ℕ) [Fact p.Prime], IsPerfectoidTateRing p B → IsPerfectoidTateRing p C) ∧
      ∃ g : C →+* (residueFieldValuation y.val).Completion, Continuous g ∧
        g.comp (presentationLimitHomPairHom Q W S R hQ hW w).toRingHom =
          residueFieldCompletionMap y.val := by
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
  refine ⟨Completion L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,R,W,hW,w,?_,hw.symm ▸ hy',hw.symm ▸ ht',?_,?_⟩
  · unfold w
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact isOpenImmersion_presentationLimitPreAdicSpaceComap_toCompletionLocHom
      Q hQ t.num t.den L d ht hs
  · intro p _ _
    exact rational p c Q
  · obtain ⟨g,hg,he⟩ := extend_y S Q y c hy'
    refine ⟨g,hg,?_⟩
    unfold w
    rw [presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap]
    unfold u
    rw [toRingHom_toCompletionLocHom]
    exact he

end ScottishTwentyFive.Eventual.Rigid
end
