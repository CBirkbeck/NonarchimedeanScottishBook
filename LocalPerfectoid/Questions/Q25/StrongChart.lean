module
public import LocalPerfectoid.Questions.Q25.AffineSquare
public import LocalPerfectoid.Questions.Q25.LaurentFinite
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.RationalOpen
import TauCeti.RingTheory.Huber.LocalizationTopology.StronglyNoetherian

/-! # Explicit ring maps for open affinoid charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open Huber.PairOfDefinition ScottishBook.Question26 Model Local Descent
attribute [local instance] Classical.decEq
set_option maxHeartbeats 2300000

namespace AffineOpen
variable {X : PreAdicSpace.{0}} (a : AffineOpen X)

def ChartOn {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (t : a.B →+* B) (V : Set (spa a.S.plus)) : Prop :=
  ∃ (S : Pair B) (_ : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus) (l : aff S Q hQ ⟶ a.A),
      IsOpenImmersion l ∧ Set.range l.base = V ∧
        (presentationLimitHomPairHom a.Q Q a.S S a.hQ hQ l).toRingHom = t

theorem chart_on_loc [IsStronglyNoetherian a.B] (T : Finset a.B) (s : a.B)
    (L : Type) [CommRing L] [Algebra a.B L] [IsLocalization.Away s L]
    (d : a.Q.HasDenominatorPower T s L)
    (h₁ : 1 ∈ T) :
    letI := a.Q.locUniformSpace T s L d
    letI := a.Q.isUniformAddGroup_locUniformSpace T s L d
    letI := a.Q.isTopologicalRing_locUniformSpace T s L d
    letI := a.Q.isTateRing_completion_locTopology_of_isTateRing T s L d
    ChartOn a (a.Q.toCompletionLoc T s L d) (spaBasicOpen a.S.plus T s) := by
  have ht : IsOpen (Ideal.span (T : Set a.B) : Set a.B) := by
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span h₁) isUnit_one]
    exact isOpen_univ
  have ht' : Ideal.span (insert s (T : Set a.B)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert_of_mem s h₁)) isUnit_one
  let S := a.S
  let Q := a.Q
  let := Q.locUniformSpace T s L d
  have := Q.isUniformAddGroup_locUniformSpace T s L d
  have := Q.isTopologicalRing_locUniformSpace T s L d
  have := Q.isTateRing_completion_locTopology_of_isTateRing T s L d
  have := Q.isStronglyNoetherian_completion T s L d ht'
  let R := Q.rationalLocalizationPair S a.hQ T s L d
  let W := Q.completionLocalization T s L d
  have hW : W.ringOfDefinition ≤ R.plus :=
    Q.completionLocalization_ringOfDefinition_le_rationalLocalizationPair S a.hQ T s L d
  have hR := isSheafyForEveryPresentation_of_isStronglyNoetherian R.isRingOfIntegralElements
  have hs := hR.isSheaf W hW
  let u := Q.toCompletionLocHom S a.hQ T s L d
  let w := presentationLimitPreAdicSpacePairComap Q W a.hQ hW hs u
  refine ⟨R,hR,W,hW,w,?_,?_,?_⟩
  · unfold w
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact isOpenImmersion_presentationLimitPreAdicSpaceComap_toCompletionLocHom Q a.hQ T s L d ht hs
  · unfold w
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact range_presentationLimitPreAdicSpaceComap_toCompletionLocHom_base Q a.hQ T s L d hs
  · unfold w
    rw [presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap]
    exact toRingHom_toCompletionLocHom ..

theorem nested_pull (b d : AffineOpen X) (l : b.A ⟶ a.A) (v : d.A ⟶ a.A)
    (p : d.A ⟶ b.A) (h : p ≫ l = v) :
    (b.pull d p).toRingHom.comp (a.pull b l).toRingHom = (a.pull d v).toRingHom := by
  rw [←Pair.Hom.toRingHom_comp]
  unfold pull
  rw [←presentationLimitHomPairHom_comp,h]

end AffineOpen
end ScottishTwentyFive.Eventual.Rigid
end
