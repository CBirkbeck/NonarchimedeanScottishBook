module
public import LocalPerfectoid.Questions.Q18.TotalEquiv

/-! # Adic maps into the completed affinoid tower

The source is any complete Hausdorff uniform sheafy affinoid. Neither
a fixed map to the base nor an étaleness condition on the source is needed.
-/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid.Successive

open CategoryTheory TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site

variable {R : Type} [CommRing R] {B : ℕ → CommAlgCat.FiniteEtale.{0} R}
    (f : ∀ n, B n ⟶ B (n+1))
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
    [CompleteSpace R] [T2Space R] [IsStablyUniform R] (S : Pair R)
    (hs : ∀ n, Function.Surjective (adicMap S (f n)).left.hom.base)
    {π : R} (hπ : IsPseudoUniformizer π)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

local instance (i : ℕ) : IsUniform (B i).obj := IsStablyUniform.isUniform

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 350000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsHuberRing A] [IsUniform A] [CompleteSpace A] [T2Space A]
    (D : Pair A) (hD : IsSheafyForEveryPresentation D.plus)
    (hT : IsSheafyForEveryPresentation (totalPair f S hs hπ).plus)

/-- The universal property on complete uniform affinoid test spaces. -/
theorem cone_adic
    (g : ∀ i, ofPair D hD ⟶ ofPair (pair S (B i)) (sheafy S (B i)))
    (hg : ∀ i j (h : i ≤ j),
      g j ≫ comapOfPair (sheafy S (B i)) (sheafy S (B j)) (Affinoid.lift S (seq f i j h)) = g i) :
    ∃! F : ofPair D hD ⟶ ofPair (totalPair f S hs hπ) hT, ∀ i,
      F ≫ comapOfPair (sheafy S (B i)) hT (projection f S hs hπ i) = g i := by
  let v (i : ℕ) : (pair S (B i)).Hom D := ofPairHomEquiv (sheafy S (B i)) hD (g i)
  have hv (i j : ℕ) (h : i ≤ j) :
      (v j).toRingHom.comp (ringMap f i j h) = (v i).toRingHom := by
    have e := congrArg (ofPairHomEquiv (sheafy S (B i)) hD) (hg i j h)
    rw [ofPairHomEquiv_comp, ofPairHomEquiv_comapOfPair] at e
    rw [← pairMap_ring f S, ← Pair.Hom.toRingHom_comp]
    exact congrArg Pair.Hom.toRingHom e
  obtain ⟨F,hF,hu⟩ := Analytic.limitPair_lift (ringMap f) (embedding f S hs)
    (first_unit (B := B) hπ) (pairs (B := B) S) (transition_plus f S) D v hv
  refine ⟨comapOfPair hT hD F, ?_, ?_⟩
  · intro i
    apply (ofPairHomEquiv (sheafy S (B i)) hD).injective
    rw [ofPairHomEquiv_comp, ofPairHomEquiv_comapOfPair, ofPairHomEquiv_comapOfPair]
    exact hF i
  · intro G hG
    apply (ofPairHomEquiv hT hD).injective
    rw [ofPairHomEquiv_comapOfPair]
    apply hu
    intro i
    have e := congrArg (ofPairHomEquiv (sheafy S (B i)) hD) (hG i)
    rw [ofPairHomEquiv_comp, ofPairHomEquiv_comapOfPair] at e
    exact e

end ScottishEighteen.Affinoid.Successive
end
