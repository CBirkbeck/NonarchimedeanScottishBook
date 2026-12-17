module

public import LocalPerfectoid.Questions.Q18.PairSite
public import LocalPerfectoid.Questions.Q18.FullSite
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.Huber.Pair.Finite.Basic
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic

/-! # Realizing the finite étale pair site when the pairs are sheafy -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.PairSite
open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory Opposite
open Affinoid

variable {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A]
    (S : Pair A)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2

/-- Only the finite étale pairs need to be sheafy. This condition is
unconditional in particular over strongly noetherian Tate rings. -/
def SheafyStages : Prop :=
  ∀ {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
    [IsTateRing D] [CompleteSpace D] [T2Space D] {T : Pair D} (f : S.Hom T),
      f.IsFiniteEtale → IsSheafyForEveryPresentation T.plus

theorem sheafyStages_of_strong [IsStronglyNoetherian A] : SheafyStages S := by
  intro D _ _ _ _ _ _ _ T f hf
  have :=
    hf.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  exact isSheafyForEveryPresentation_of_isStronglyNoetherian T.isRingOfIntegralElements

variable (h : SheafyStages S)

abbrev baseSheaf (h : SheafyStages S) : IsSheafyForEveryPresentation S.plus :=
  h _ (Pair.Hom.isFiniteEtale_id _)

abbrev chartSheaf (h : SheafyStages S) (B : CommAlgCat.FiniteEtale.{0} A) :
    IsSheafyForEveryPresentation (pair S B).plus :=
  h _ (Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _)

abbrev space (h : SheafyStages S) (B : CommAlgCat.FiniteEtale.{0} A) :
    Over (ofPair S (baseSheaf S h)) :=
  Over.mk (comapOfPair (baseSheaf S h) (chartSheaf S h B) (baseMap S B))

variable {B C : CommAlgCat.FiniteEtale.{0} A}

theorem space_hom (B : CommAlgCat.FiniteEtale.{0} A) : (space S h B).hom =
    comapOfPair (baseSheaf S h) (chartSheaf S h B) (baseMap S B) := Over.mk_hom _

def spaceMap (f : B ⟶ C) : space S h C ⟶ space S h B :=
  Over.homMk (comapOfPair (chartSheaf S h B) (chartSheaf S h C) (lift S f)) (by
    rw [space_hom, space_hom, ← comapOfPair_comp, lift_comp])

theorem spaceMap_left (f : B ⟶ C) :
    (spaceMap S h f).left = comapOfPair (chartSheaf S h B) (chartSheaf S h C) (lift S f) :=
  rfl

def realize : (CommAlgCat.FiniteEtale.{0} A)ᵒᵖ ⥤ Over (ofPair S (baseSheaf S h)) where
  obj X := space S h X.unop
  map f := spaceMap S h f.unop
  map_id X := by
    apply Over.OverMorphism.ext
    have e : lift S (𝟙 X.unop) = Pair.Hom.id (pair S X.unop) := by
      apply Pair.Hom.ext
      rw [lift, Pair.finiteAlgebra.lift_toRingHom, Pair.Hom.toRingHom_id]
      rfl
    rw [spaceMap_left, Over.id_left]
    change comapOfPair _ _ (lift S (𝟙 X.unop)) = _
    rw [e, comapOfPair_id]
    rfl
  map_comp {X Y Z} f g := by
    apply Over.OverMorphism.ext
    have e : lift S (g.unop ≫ f.unop) = (lift S f.unop).comp (lift S g.unop) := by
      apply Pair.Hom.ext
      simp only [lift, Pair.Hom.toRingHom_comp, Pair.finiteAlgebra.lift_toRingHom]
      rfl
    rw [spaceMap_left, Over.comp_left, spaceMap_left, spaceMap_left, ← comapOfPair_comp]
    rw [unop_comp, e]

instance : (realize S h).Faithful where
  map_injective {X Y} f g he := by
    have hh : (spaceMap S h f.unop).left = (spaceMap S h g.unop).left :=
      congrArg Over.Hom.left he
    rw [spaceMap_left, spaceMap_left] at hh
    have he' := congrArg (ofPairHomEquiv (chartSheaf S h Y.unop) (chartSheaf S h X.unop)) hh
    rw [ofPairHomEquiv_comapOfPair, ofPairHomEquiv_comapOfPair] at he'
    have hφ := congrArg Pair.Hom.toRingHom he'
    simp only [lift, Pair.finiteAlgebra.lift_toRingHom] at hφ
    apply Quiver.Hom.unop_inj
    apply InducedCategory.hom_ext
    apply CommAlgCat.hom_ext
    exact AlgHom.ext (fun a ↦ DFunLike.congr_fun hφ a)

instance : (realize S h).Full where
  map_surjective {X Y} f := by
    change space S h X.unop ⟶ space S h Y.unop at f
    let ψ := ofPairHomEquiv (chartSheaf S h Y.unop) (chartSheaf S h X.unop) f.left
    have hw : ψ.comp (baseMap S Y.unop) = baseMap S X.unop := by
      let hs := baseSheaf S h
      have e := congrArg (ofPairHomEquiv hs (chartSheaf S h X.unop)) (Over.w f)
      rw [space_hom, space_hom, ofPairHomEquiv_comp, ofPairHomEquiv_comapOfPair,
        ofPairHomEquiv_comapOfPair] at e
      exact e
    let χ := baseMap S X.unop
    let e := Pair.finiteAlgebra.homEquiv (B := Y.unop.obj) χ
      (Pair.finiteAlgebra.algebraHom_toRingHom _ _)
    let g : Y.unop ⟶ X.unop := ObjectProperty.homMk (CommAlgCat.ofHom (e ⟨ψ, hw⟩))
    have hψ : lift S g = ψ := by
      change Pair.finiteAlgebra.lift χ _ (e ⟨ψ, hw⟩) = ψ
      rw [← Pair.finiteAlgebra.homEquiv_symm_apply]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨ψ, hw⟩)
    refine ⟨g.op, Over.OverMorphism.ext ?_⟩
    change (spaceMap S h g).left = f.left
    rw [spaceMap_left, hψ]
    exact comapOfPair_ofPairHomEquiv _ _ _

theorem in_image_aux (C : CommAlgCat.FiniteEtale A) {D : Type} [CommRing D] [TopologicalSpace D]
    [IsTopologicalRing D]
    [IsHuberRing D] {T : Pair D} (hT : IsSheafyForEveryPresentation T.plus)
    (φ : S.Hom T) (hφ : φ.IsFiniteEtale)
    (i : C.obj →+* D) (j : D →+* C.obj)
    (hi : i.comp (baseMap S C).toRingHom = φ.toRingHom)
    (hj : j.comp φ.toRingHom = (baseMap S C).toRingHom)
    (hij : i.comp j = RingHom.id D) (hji : j.comp i = RingHom.id C.obj) :
    (realize S h).essImage (Over.mk (comapOfPair
      (baseSheaf S h) hT φ)) := by
  obtain ⟨u, hu⟩ := (Pair.finiteAlgebra.isFiniteEtale_algebraHom S C.obj).exists_hom φ i hi
  obtain ⟨v, hv⟩ := hφ.exists_hom (baseMap S C) j hj
  have huv : u.comp v = Pair.Hom.id T := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hu, hv, Pair.Hom.toRingHom_id]
    exact hij
  have hvu : v.comp u = Pair.Hom.id (pair S C) := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hu, hv, Pair.Hom.toRingHom_id]
    exact hji
  have hc : v.comp φ = baseMap S C := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hv, hj]
  let e : ofPair (pair S C) (chartSheaf S h C) ≅ ofPair T hT :=
    { hom := comapOfPair hT (chartSheaf S h C) v
      inv := comapOfPair (chartSheaf S h C) hT u
      hom_inv_id := by rw [← comapOfPair_comp, hvu, comapOfPair_id]
      inv_hom_id := by rw [← comapOfPair_comp, huv, comapOfPair_id] }
  refine ⟨op C, ⟨Over.isoMk e ?_⟩⟩
  change comapOfPair hT (chartSheaf S h C) v ≫ comapOfPair
    (baseSheaf S h) hT φ = _
  rw [← comapOfPair_comp, hc]
  rfl

/-- This category contains the spectrum of *every* finite étale Huber
pair over S, for its own topology and its given plus ring. -/
theorem in_image {D : Type} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]
    [IsHuberRing D] {T : Pair D} (hT : IsSheafyForEveryPresentation T.plus)
    (φ : S.Hom T) (hφ : φ.IsFiniteEtale) :
    (realize S h).essImage (Over.mk (comapOfPair
      (baseSheaf S h) hT φ)) := by
  let := φ.toRingHom.toAlgebra
  have hf : Module.Finite A D := hφ.finite
  have he : Algebra.Etale A D := RingHom.etale_algebraMap.mp hφ.etale
  let C : CommAlgCat.FiniteEtale A := ⟨CommAlgCat.of A D, hf, he⟩
  apply in_image_aux S h C hT φ hφ (RingHom.id D) (RingHom.id D)
  · rw [baseMap, Pair.finiteAlgebra.algebraHom_toRingHom]
    rfl
  · rw [baseMap, Pair.finiteAlgebra.algebraHom_toRingHom]
    rfl
  · rfl
  · rfl

end ScottishEighteen.PairSite
end
