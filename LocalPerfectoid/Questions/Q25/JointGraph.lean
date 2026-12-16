module
public import LocalPerfectoid.Questions.Q25.GermBound

/-! # Extending a joint subring of two uniform affinoids -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite

set_option maxHeartbeats 1800000

variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    (R : Pair C) (hR : IsSheafyForEveryPresentation R.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
variable {X Z : PreAdicSpace.{0}}

/-- The entire image is contained in a single affinoid open. -/
def InAffine (l : Z ⟶ X) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (S : Pair B) (_ : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus) (w : aff S Q hQ ⟶ X),
    IsOpenImmersion w ∧ Set.range l.base ⊆ Set.range w.base

variable [IsUniform C] [IsUniform B]

/-- The two projections need only be jointly defined on a subring.
Integrality passes to its closure. -/
theorem extend_joint (J : Subring (C × B))
    (hplus : ∀ x : J, x.val.1 ∈ R.plus → x.val.2 ∈ S.plus)
    (hd : DenseRange (fun x : J ↦ x.val.1))
    (π : J) (hu : IsUnit π) (ht : IsTopologicallyNilpotent π.val) :
    ∃ θ : C →+* B, Continuous θ ∧ (∀ a ∈ R.plus, θ a ∈ S.plus) ∧
      ∀ x : J, θ x.val.1 = x.val.2 := by
  let G := J.topologicalClosure
  have hc : IsClosed (G : Set (C × B)) := J.isClosed_topologicalClosure
  have : CompleteSpace G := hc.completeSpace_coe
  let g := G.subtype
  let j : G →+* C := (RingHom.fst C B).comp g
  let k : G →+* B := (RingHom.snd C B).comp g
  have hj : Continuous j := continuous_fst.comp continuous_subtypeVal
  have hk : Continuous k := continuous_snd.comp continuous_subtypeVal
  have lo (x : G) (hx : j x ∈ R.plus) : k x ∈ S.plus := by
    have hsc : IsClosed (S.plus : Set B) :=
      S.plus.toAddSubgroup.isClosed_of_isOpen S.isRingOfIntegralElements.isOpen
    by_contra h
    obtain ⟨_,⟨ha,hb⟩,hz⟩ := mem_closure_iff.mp
      (show x.val ∈ closure (J : Set (C × B)) from x.property) _
      (R.isRingOfIntegralElements.isOpen.prod hsc.isOpen_compl)
      ⟨hx,h⟩
    exact hb (hplus ⟨_,hz⟩ ha)
  let w : J →+* G := Subring.inclusion J.le_topologicalClosure
  have hi : IsClosedEmbedding j := by
    apply closed_of_bounded j hj g IsInducing.subtypeVal (w π) (hu.map w) ht
      (IsUniform.isBounded_powerBoundedSubring.prod IsUniform.isBounded_powerBoundedSubring)
      (R.isRingOfIntegralElements.isOpen.mem_nhds (zero_mem _))
    intro x hx
    exact ⟨mem_powerBoundedSubring.mpr (R.isRingOfIntegralElements.isPowerBounded_of_mem hx),
      mem_powerBoundedSubring.mpr (S.isRingOfIntegralElements.isPowerBounded_of_mem (lo x hx))⟩
  have hj' : Surjective j := by
    intro c
    apply closure_minimal _ hi.isClosed_range (hd c)
    intro x hx
    obtain ⟨a,rfl⟩ := hx
    exact ⟨w a,rfl⟩
  let e := RingEquiv.ofBijective j ⟨hi.injective,hj'⟩
  have he : Continuous e.symm := hi.isInducing.continuous_iff.mpr
    (show Continuous (e ∘ e.symm) by simp only [Function.comp_def, RingEquiv.apply_symm_apply]; exact continuous_id)
  refine ⟨k.comp e.symm.toRingHom,hk.comp he,fun x hx ↦ lo _ ?_,fun a ↦ ?_⟩
  · change e (e.symm x) ∈ R.plus
    rwa [e.apply_symm_apply]
  · change k (e.symm (e (w a))) = a.val.2
    rw [e.symm_apply_apply]
    rfl

end ScottishTwentyFive.Eventual.Rigid
end
