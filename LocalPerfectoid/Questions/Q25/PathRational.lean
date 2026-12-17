module
public import LocalPerfectoid.Questions.Q25.Cylinder

/-! # Rational restriction of perfectoid path charts -/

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

/-- Realize an exact rational subdomain of a perfectoid chart. -/
theorem perfect_rational_chart (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p B]
    (U : Opens (spa S.plus)) (hU : U ∈ spaRationalOpens S.plus) :
    ∃ (C : Type) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
      (_ : IsTopologicalRing C) (_ : IsTateRing C) (_ : CompleteSpace C) (_ : T2Space C)
      (_ : IsPerfectoidTateRing p C) (R : Pair C) (_ : IsSheafyForEveryPresentation R.plus)
      (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
      (w : aff R W hW ⟶ aff S Q hQ),
      IsOpenImmersion w ∧ Set.range w.base = (U : Set (spa S.plus)) ∧
      let v := (presentationLimitHomPairHom Q W S R hQ hW w).toRingHom
      Dense {x : C | ∃ a b : B, IsUnit (v b) ∧ x * v b = v a} := by
  obtain ⟨T, s, ht, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hU
  let c : RationalChart B := ⟨s, T, IsTateRing.eq_top_of_isOpen ht⟩
  have := LocalPerfectoid.ScottishBook.Step.stable p B
  let L := Localization.Away s
  let d := Q.hasDenominatorPower_of_isOpen_span T s L ht
  let := Q.locUniformSpace T s L d
  have := Q.isUniformAddGroup_locUniformSpace T s L d
  have := Q.isTopologicalRing_locUniformSpace T s L d
  have := Q.isTateRing_completion_locTopology_of_isTateRing T s L d
  have := Q.isStablyUniform_completion_locTopology T s L d ht
  let R := Q.rationalLocalizationPair S hQ T s L d
  let W := Q.completionLocalization T s L d
  have hW : W.ringOfDefinition ≤ R.plus :=
    Q.completionLocalization_ringOfDefinition_le_rationalLocalizationPair S hQ T s L d
  have hR := isSheafyForEveryPresentation_of_isStablyUniform R.isRingOfIntegralElements
  let u := Q.toCompletionLocHom S hQ T s L d
  have hs := hR.isSheaf W hW
  let w := presentationLimitPreAdicSpacePairComap Q W hQ hW hs u
  have hw : Set.range w.base = (spaBasicOpen S.plus T s : Set (spa S.plus)) := by
    unfold w
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact range_presentationLimitPreAdicSpaceComap_toCompletionLocHom_base Q hQ T s L d hs
  have hC : IsPerfectoidTateRing p (Completion L) := rational p c Q
  refine ⟨Completion L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hC, R, hR, W, hW, w, ?_, hw, ?_⟩
  · unfold w
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact isOpenImmersion_presentationLimitPreAdicSpaceComap_toCompletionLocHom
      Q hQ T s L d ht hs
  · unfold w
    rw [presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap]
    let v := Q.toCompletionLoc T s L d
    obtain ⟨hu, hd⟩ := fractions_completion (s := s) (S := L) (RingHom.id _)
      continuous_id surjective_id v
        (fun a ↦ by rw [RingHom.id_apply]; exact (Q.toCompletionLoc_apply _ _ _ _ _).symm)
    unfold u
    rw [toRingHom_toCompletionLocHom]
    apply hd.mono
    rintro x ⟨n, a, hx⟩
    refine ⟨a, s ^ n, ?_, ?_⟩
    · rw [map_pow]
      exact hu.pow n
    · rw [map_pow]
      exact hx

end ScottishTwentyFive.Eventual.Rigid
end
