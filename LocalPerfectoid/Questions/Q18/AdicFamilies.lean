module

public import LocalPerfectoid.Questions.Q18.AdicStage
public import LocalPerfectoid.Questions.Q18.FrameFamilies
public import LocalPerfectoid.Questions.Q18.TotalHom

/-! # Compatible morphisms on an affinoid chart of the analytic étale site -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive

set_option maxHeartbeats 1200000

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [IsStablyUniform R]
    (S : Pair R) {B : ℕ → CommAlgCat.FiniteEtale.{0} R} (t : ∀ n, B n ⟶ B (n+1))
    {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T0Space A]
    (D : Pair A) (hD : IsSheafyForEveryPresentation D.plus)
    (a : S.Hom D) (U : Etale S) (e : space U ≅ ofPair D hD)
    (he : e.hom ≫ comapOfPair
      (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements) hD a = U.obj.hom)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

/-- A compatible family of maps from an affinoid test object to the
finite covers is a compatible family of Huber-pair maps over the base. -/
def adicFamilies : MorphismFamily S t U ≃ PairFamily S t D a := by
  let liftBack (v : PairFamily S t D a) (i : ℕ) :=
    (stageEquiv S D hD U e a he (B i)).symm ⟨v.val i,v.property.1 i⟩
  have recovers (v : PairFamily S t D a) (i : ℕ) :
      onStage S D hD U e (B i) (liftBack v i) = v.val i :=
    congrArg Subtype.val ((stageEquiv S D hD U e a he (B i)).apply_symm_apply
      ⟨v.val i,v.property.1 i⟩)
  refine {
    toFun := fun f ↦ ⟨fun i ↦ onStage S D hD U e (B i) (f.val i),
      fun i ↦ onStage_base S D hD U e a he (B i) _,?_⟩
    invFun := fun v ↦ ⟨liftBack v,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i j h
    rw [← onStage_comp S D hD U e t h,f.property i j h]
  · intro i j h
    apply onStage_injective S D hD U e
    rw [onStage_comp,recovers,recovers,v.property.2 i j h]
  · intro f
    apply Subtype.ext
    funext i
    exact (stageEquiv S D hD U e a he (B i)).symm_apply_apply (f.val i)
  · intro v
    exact Subtype.ext (funext (recovers v))

theorem adicFamilies_apply (f : MorphismFamily S t U) (i : ℕ) :
    (adicFamilies S t D hD a U e he f).val i =
      ofPairHomEquiv (sheafy S (B i)) hD (e.inv ≫ stageMap S U _ (f.val i)) := rfl

theorem adicFamilies_symm_apply (v : PairFamily S t D a) (i : ℕ) :
    stageMap S U _ (((adicFamilies S t D hD a U e he).symm v).val i) =
      e.hom ≫ comapOfPair (sheafy S (B i)) hD (v.val i) := rfl

end ScottishEighteen.Affinoid
end
