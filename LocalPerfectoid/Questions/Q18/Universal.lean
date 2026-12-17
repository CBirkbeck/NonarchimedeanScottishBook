module
public import LocalPerfectoid.Questions.Q18.ConeLocal
public import LocalPerfectoid.Questions.Q18.ConeExt
public import LocalPerfectoid.Questions.Q18.ConeGlue

/-! # The universal property on arbitrary perfectoid test spaces -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid.Successive

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open Site Patch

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

open TauCeti.AdicSpace ScottishTwentyFive.Eventual.Rigid ScottishBook.Question26

variable (hT : IsSheafyForEveryPresentation (totalPair f S hs hπ).plus)
    {Z : AdicSpace.{0}} (L : ∀ i, Z ⟶ ofPair (pair S (B i)) (sheafy S (B i)))
    (hL : ∀ i j (h : i ≤ j),
      L j ≫ comapOfPair (sheafy S (B i)) (sheafy S (B j)) (Affinoid.lift S (seq f i j h)) = L i)

theorem glue_adic
    (hl : ∀ z : Z.obj, ∃ (W : PreAdicSpace.{0}) (w : W ⟶ Z.obj),
      PreAdicSpace.IsOpenImmersion w ∧ z ∈ Set.range w.base ∧
      ∃ g : W ⟶ (ofPair (totalPair f S hs hπ) hT).obj,
        ∀ i, g ≫ (comapOfPair (sheafy S (B i)) hT (projection f S hs hπ i)).hom =
          w ≫ (L i).hom) :
    ∃! F : Z ⟶ ofPair (totalPair f S hs hπ) hT, ∀ i,
      F ≫ comapOfPair (sheafy S (B i)) hT (projection f S hs hπ i) = L i := by
  obtain ⟨g,hg,hu⟩ := glue_cone
    (X := fun i ↦ (ofPair (pair S (B i)) (sheafy S (B i))).obj)
    (fun i ↦ (comapOfPair (sheafy S (B i)) hT (projection f S hs hπ i)).hom)
    (fun h ↦ cone_ext f S hs hπ hT h) Z.property.isSheafy (fun i ↦ (L i).hom) hl
  refine ⟨ObjectProperty.homMk g, fun i ↦ InducedCategory.hom_ext (hg i), ?_⟩
  intro F hF
  exact InducedCategory.hom_ext (hu F.hom (fun i ↦ congrArg (fun a ↦ a.hom) (hF i)))

include hL in
/-- The source can be any perfectoid space, with no affinoid or
quasicompactness requirement. Only sheafiness is needed at the target. -/
theorem perfectoid_lift {q : ℕ} (hZ : IsPerfectoidSpace q Z.obj) :
    ∃! F : Z ⟶ ofPair (totalPair f S hs hπ) hT, ∀ i,
      F ≫ comapOfPair (sheafy S (B i)) hT (projection f S hs hπ i) = L i :=
  glue_adic f S hs hπ hT L (cone_local f S hs hπ hT L hL hZ)

end ScottishEighteen.Affinoid.Successive
end
