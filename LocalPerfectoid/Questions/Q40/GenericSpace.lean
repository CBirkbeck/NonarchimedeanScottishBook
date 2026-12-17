module

public import LocalPerfectoid.Questions.Q40.GenericFibre
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic

/-! # Adic spaces with a specified open integral model

Use the plus closure of the model to construct a Huber pair. On points
its inequalities reduce exactly to those of the original model.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.GoodReduction
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory

variable {A D E : Type} [CommRing A] [CommRing D] [CommRing E]
  [UniformSpace A] [UniformSpace D] [UniformSpace E]
  [IsTopologicalRing A] [IsTopologicalRing D] [IsTopologicalRing E]
  [IsTateRing A] [IsTateRing D] [IsTateRing E]
  {U : Subring A} {V : Subring D} {W : Subring E}
  (hu : U ≤ powerBoundedSubring A) (hv : V ≤ powerBoundedSubring D)
  (hw : W ≤ powerBoundedSubring E)
  (ha : IsStablyUniform A) (hd : IsStablyUniform D) (he : IsStablyUniform E)

def modelPair : Pair A :=
  Pair.mk _ (isRingOfIntegralElements_plusClosure (X := (U : Set A)) hu)

include ha in
theorem modelSheaf : IsSheafyForEveryPresentation (modelPair hu).plus :=
  isSheafyForEveryPresentation_of_isStablyUniform (modelPair hu).isRingOfIntegralElements

def modelSpace := AdicSpace.ofPair (modelPair hu) (modelSheaf hu ha)

theorem modelSpa : spa (modelPair hu).plus = spa U := by
  ext x
  exact (mem_spa_plusClosure_iff _ x).trans (mem_spa_iff _ x).symm

def modelPoints : (modelSpace hu ha).obj ≃ₜ spa U :=
  (AdicSpace.ofPairHomeomorph (modelPair hu) (modelSheaf hu ha)).trans
    (Homeomorph.setCongr (modelSpa hu))

def modelHom (f : A →+* D) (hc : Continuous f) (hf : ∀ x ∈ U, f x ∈ V) :
    (modelPair hu).Hom (modelPair hv) where
  toRingHom := f
  continuous_toRingHom := hc
  map_mem_plus x hx := by
    have hi := (modelPair hv).isRingOfIntegralElements
    have := hi.isIntegrallyClosedIn
    apply plusClosure_le (X := f '' (U : Set A)) hi.isOpen
      (fun _ ⟨z, hz, heq⟩ ↦ heq ▸ subset_plusClosure (V : Set D) (hf z hz))
    exact map_plusClosure_le hc (U : Set A) ⟨x, hx, rfl⟩

def modelMap (f : A →+* D) (hc : Continuous f) (hf : ∀ x ∈ U, f x ∈ V) :
    modelSpace hv hd ⟶ modelSpace hu ha :=
  AdicSpace.comapOfPair (modelSheaf hu ha) (modelSheaf hv hd) (modelHom hu hv f hc hf)

theorem modelPoints_map (f : A →+* D) (hc : Continuous f) (hf : ∀ x ∈ U, f x ∈ V)
    (z : (modelSpace hv hd).obj) :
    modelPoints hu ha ((modelMap hu hv ha hd f hc hf).hom.base z) =
      spaComap f hc U V hf (modelPoints hv hd z) := by
  apply Subtype.ext
  change ((AdicSpace.ofPairHomeomorph _ (modelSheaf hu ha))
    ((AdicSpace.comapOfPair _ _ (modelHom hu hv f hc hf)).hom.base z)).val = _
  erw [AdicSpace.ofPairHomeomorph_comapOfPair_apply, Pair.Hom.spaComap_val, spaComap_val]
  rfl

theorem modelMap_comp (f : A →+* D) (g : D →+* E) (k : A →+* E)
    (fc : Continuous f) (gc : Continuous g) (kc : Continuous k)
    (fp : ∀ x ∈ U, f x ∈ V) (gp : ∀ x ∈ V, g x ∈ W) (kp : ∀ x ∈ U, k x ∈ W)
    (hk : g.comp f = k) :
    modelMap hv hw hd he g gc gp ≫ modelMap hu hv ha hd f fc fp =
      modelMap hu hw ha he k kc kp := by
  unfold modelMap
  erw [← AdicSpace.comapOfPair_comp]
  exact congrArg (AdicSpace.comapOfPair _ _)
    (Pair.Hom.ext (by rw [Pair.Hom.toRingHom_comp]; exact hk))

end ScottishForty.GoodReduction
end
