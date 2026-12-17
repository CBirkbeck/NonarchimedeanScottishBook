module

public import LocalPerfectoid.Questions.Q18.CofinalQuotient

/-! # Adic morphisms from an affinoid étale test object -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive

set_option maxHeartbeats 1000000

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [IsStablyUniform R]
    (S : Pair R) {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T0Space A]
    (D : Pair A) (hD : IsSheafyForEveryPresentation D.plus)
    (U : Etale S) (e : space U ≅ ofPair D hD)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

/-- The underlying morphism, displayed with its affinoid target. -/
def stageMap (C : CommAlgCat.FiniteEtale.{0} R) (f : U ⟶ obj (standard S C)) :
    space U ⟶ ofPair (pair S C) (sheafy S C) := Site.adic f

/-- Evaluate a finite-level morphism on the given affinoid chart. -/
def onStage (C : CommAlgCat.FiniteEtale.{0} R) (f : U ⟶ obj (standard S C)) :
    (pair S C).Hom D :=
  ofPairHomEquiv (sheafy S C) hD (e.inv ≫ stageMap S U _ f)

theorem onStage_comp {B : ℕ → CommAlgCat.FiniteEtale.{0} R}
    (t : ∀ n, B n ⟶ B (n+1)) {i j : ℕ} (h : i ≤ j) (f : U ⟶ obj (standard S (B j))) :
    onStage S D hD U e _ (f ≫ transition t S i j h) =
      (onStage S D hD U e _ f).comp (Affinoid.lift S (seq t i j h)) := by
  change ofPairHomEquiv (sheafy S (B i)) hD
    (e.inv ≫ (stageMap S U _ f ≫ comapOfPair (sheafy S (B i)) (sheafy S (B j))
      (Affinoid.lift S (seq t i j h)))) = _
  rw [← Category.assoc,ofPairHomEquiv_comp,ofPairHomEquiv_comapOfPair]
  rfl

theorem onStage_injective (C : CommAlgCat.FiniteEtale.{0} R) :
    Function.Injective (onStage S D hD U e C) := by
  intro f g h
  exact Site.ext ((cancel_epi e.inv).mp ((ofPairHomEquiv (sheafy S C) hD).injective h))

variable (a : S.Hom D) (he : e.hom ≫ comapOfPair
    (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements) hD a = U.obj.hom)

include he in
theorem onStage_base (C : CommAlgCat.FiniteEtale.{0} R) (f : U ⟶ obj (standard S C)) :
    (onStage S D hD U e C f).comp (baseMap S C) = a := by
  have hS := isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements
  have h : (e.inv ≫ stageMap S U _ f) ≫ comapOfPair hS (sheafy S C) (baseMap S C) =
      comapOfPair hS hD a := by
    rw [Category.assoc]
    change e.inv ≫ f.hom.left ≫ (obj (standard S C)).obj.hom = _
    rw [Over.w,← he]
    exact e.inv_hom_id_assoc _
  have h' := congrArg (ofPairHomEquiv hS hD) h
  rw [ofPairHomEquiv_comp,ofPairHomEquiv_comapOfPair,ofPairHomEquiv_comapOfPair] at h'
  exact h'

/-- Huber's bijection, with the triangle over the base imposed on both sides. -/
def stageEquiv (C : CommAlgCat.FiniteEtale.{0} R) :
    (U ⟶ obj (standard S C)) ≃ {v : (pair S C).Hom D // v.comp (baseMap S C) = a} where
  toFun f := ⟨onStage S D hD U e C f,onStage_base S D hD U e a he C f⟩
  invFun v := Site.over (e.hom ≫ comapOfPair (sheafy S C) hD v.val) (by
    change (_ ≫ _) ≫ (Affinoid.adic S C).hom = _
    rw [adic_hom,Category.assoc,← comapOfPair_comp,v.property]
    exact he)
  left_inv f := by
    apply Site.ext
    change e.hom ≫ comapOfPair (sheafy S C) hD (onStage S D hD U e C f) = _
    rw [onStage,comapOfPair_ofPairHomEquiv,Iso.hom_inv_id_assoc]
    rfl
  right_inv v := by
    apply Subtype.ext
    change ofPairHomEquiv (sheafy S C) hD
      (e.inv ≫ e.hom ≫ comapOfPair (sheafy S C) hD v.val) = v.val
    rw [Iso.inv_hom_id_assoc,ofPairHomEquiv_comapOfPair]

end ScottishEighteen.Affinoid
end
