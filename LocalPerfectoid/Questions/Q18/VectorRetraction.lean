module

public import LocalPerfectoid.Questions.Q18.VectorFunctor
public import LocalPerfectoid.Questions.Q18.AdicFamilies
public import LocalPerfectoid.Questions.Q18.TowerMap

/-! # A section of a finite étale tower splits its completed pair -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.Perfectoid
open Site Successive

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [IsStablyUniform R]
    (S : Pair R) {B : ℕ → CommAlgCat.FiniteEtale.{0} R} (t : ∀ n, B n ⟶ B (n+1))
    (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
    {π : R} (hπ : IsPseudoUniformizer π)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 350000

/-- This section is defined on the completed pair before sheafiness is known. -/
def sectionHom (v : MorphismFamily S t (object (idEtale S))) :
    TotalHom t S hs hπ S (Pair.Hom.id S) := by
  have : IsUniform R := IsStablyUniform.isUniform
  let hS := isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements
  let a := Pair.Hom.id S
  let e : space (object (idEtale S)) ≅ ofPair S hS := Iso.refl _
  have he : e.hom ≫ comapOfPair hS hS a = (object (idEtale S)).obj.hom := by
    unfold a
    rw [comapOfPair_id,Category.comp_id]
    rfl
  exact (totalEquiv t S hs hπ S a).symm
    (adicFamilies S t S hS a (object (idEtale S)) e he v)

/-- A tower with a compatible section is perfectoid exactly over a
perfectoid base. The forward implication uses surjectivity of the
retraction. The reverse implication works even without a section. -/
theorem perfectoid_iff_of_section (p : ℕ) [Fact p.Prime]
    (v : MorphismFamily S t (object (idEtale S))) :
    IsPerfectoidTateRing p (Total t S hs hπ) ↔ IsPerfectoidTateRing p R := by
  constructor
  · intro h
    have : IsUniform R := IsStablyUniform.isUniform
    let a := sectionHom S t hs hπ v
    apply dense_perfectoid_images p Set.univ dense_univ
    intro y _
    refine ⟨Total t S hs hπ,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,h,a.val.toRingHom,a.val.continuous_toRingHom,
      (totalBase t S hs hπ).toRingHom y,?_⟩
    have he := congrArg Pair.Hom.toRingHom a.property
    rw [Pair.Hom.toRingHom_comp,Pair.Hom.toRingHom_id] at he
    exact DFunLike.congr_fun he y
  · intro h
    exact perfectoid_of_factor t S hs hπ p (RingHom.id R) (totalBase t S hs hπ).toRingHom
      continuous_id (totalBase t S hs hπ).continuous_toRingHom rfl

variable {L : ℕ → AbSheaf (S := S)} {f : ∀ n, L (n+1) ⟶ L n}

/-- The zero section at every level is compatible for any additive tower. -/
def zeroVectorSection (e : MorphismFamily.presheaf S t ≅ VectorFamily.presheaf L f) :
    MorphismFamily S t (object (idEtale S)) :=
  e.inv.app (op (object (idEtale S)))
    (show VectorFamily L f (object (idEtale S)) from ⟨fun _ ↦ 0,fun _ ↦ map_zero _⟩)

end ScottishEighteen.Affinoid
end
