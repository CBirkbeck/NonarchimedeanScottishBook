module
public import LocalPerfectoid.Questions.Q25.AmbientCover
public import Mathlib.Geometry.RingedSpace.Basic

/-! # Multiplication and inversion of pulled-back sections -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}}

variable (g : Z ⟶ X) (U : Opens X) (hU : ⊤ ≤ (Opens.map g.base).obj U)

/-- The section map along a morphism whose entire image lies in U. -/
abbrev induced : X.toRingPresheafedSpace.presheaf.obj (op U) →+* SpaceSections Z :=
  (g.c.app (op U) ≫ Z.toPresheafedSpace.presheaf.map (homOfLE hU).op).hom.val

theorem induced_res {V : Opens X} (hV : ⊤ ≤ (Opens.map g.base).obj V)
    (i : V ≤ U) (a : X.toRingPresheafedSpace.presheaf.obj (op U)) :
    induced g V hV (X.toRingPresheafedSpace.presheaf.map (homOfLE i).op a) = induced g U hU a := by
  have he : X.toPresheafedSpace.presheaf.map (homOfLE i).op ≫ g.c.app (op V) ≫
      Z.toPresheafedSpace.presheaf.map (homOfLE hV).op =
      g.c.app (op U) ≫ Z.toPresheafedSpace.presheaf.map (homOfLE hU).op := by
    erw [← Category.assoc, g.c.naturality, Category.assoc, TopCat.Presheaf.pushforward_obj_map,
      ← Functor.map_comp]
    rfl
  exact congrArg (fun u ↦ u.hom.val a) he

theorem induced_unit (hX : isSheafy X) (a : X.toRingPresheafedSpace.presheaf.obj (op U))
    (hu : IsUnit (induced g U hU a)) :
    ∃ (V : Opens X) (_hV : ⊤ ≤ (Opens.map g.base).obj V) (i : V ≤ U),
      IsUnit (X.toRingPresheafedSpace.presheaf.map (homOfLE i).op a) := by
  let W : AlgebraicGeometry.RingedSpace :=
    ⟨X.toRingPresheafedSpace, Presheaf.isSheaf_comp_of_isSheaf _ _ _ hX⟩
  refine ⟨W.basicOpen (U := U) a, ?_, W.basicOpen_le a, W.isUnit_res_basicOpen a⟩
  intro z hz
  apply (W.mem_basicOpen a (g.base z) (hU hz)).mpr
  apply isUnit_of_map_unit (g.stalkMap z).hom
  change IsUnit (g.stalkMap z (X.toRingPresheafedSpace.presheaf.germ U (g.base z) _ a))
  erw [g.stalkMap_germ_apply U z (hU hz) a]
  erw [← TopCat.Presheaf.germ_res_apply Z.toRingPresheafedSpace.presheaf (homOfLE hU) z hz]
  exact hu.map (Z.toRingPresheafedSpace.presheaf.germ ⊤ z hz).hom

theorem image_mul {a b : SpaceSections Z} (ha : a ∈ imageSections g)
    (hb : b ∈ imageSections g) : a * b ∈ imageSections g := by
  obtain ⟨U, hU, u, rfl⟩ := ha
  obtain ⟨V, hV, v, rfl⟩ := hb
  have h : ⊤ ≤ (Opens.map g.base).obj (U ⊓ V) := fun z hz ↦ ⟨hU hz, hV hz⟩
  refine ⟨U ⊓ V, h, X.toRingPresheafedSpace.presheaf.map (U.infLELeft V).op u *
    X.toRingPresheafedSpace.presheaf.map (U.infLERight V).op v, ?_⟩
  erw [map_mul (induced g (U ⊓ V) h)]
  exact congrArg₂ (· * ·) (induced_res g U hU h inf_le_left u)
    (induced_res g V hV h inf_le_right v)

theorem image_inv (hX : isSheafy X) {a : SpaceSections Z} (ha : a ∈ imageSections g)
    (hu : IsUnit a) : (↑hu.unit⁻¹ : SpaceSections Z) ∈ imageSections g := by
  obtain ⟨U, hU, u, rfl⟩ := ha
  obtain ⟨V, hV, i, h⟩ := induced_unit g U hU hX u hu
  obtain ⟨v, hv⟩ := h.exists_right_inv
  refine ⟨V, hV, v, ?_⟩
  apply hu.mul_left_cancel
  rw [hu.mul_val_inv]
  change induced g U hU u * induced g V hV _ = 1
  erw [← induced_res g U hU hV i u, ← map_mul (induced g V hV), hv, map_one]

variable {F : X ⟶ X} (T : PathCone F Y) (w : Z ⟶ Y)

theorem image_mono {i j : ℕ} (h : i ≤ j) :
    imageSections (w ≫ T.level i) ⊆ imageSections (w ≫ T.level j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← T.advance i n, ← Category.assoc]
  exact imageSections_comp _ _

theorem PathCone.images_mul {a b : SpaceSections Z} (ha : a ∈ T.images w)
    (hb : b ∈ T.images w) : a * b ∈ T.images w := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
  exact Set.mem_iUnion.mpr ⟨max i j, image_mul _ (image_mono T w (le_max_left i j) hi)
    (image_mono T w (le_max_right i j) hj)⟩

theorem PathCone.images_inv (hX : isSheafy X) {a : SpaceSections Z} (ha : a ∈ T.images w)
    (hu : IsUnit a) : (↑hu.unit⁻¹ : SpaceSections Z) ∈ T.images w := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  exact Set.mem_iUnion.mpr ⟨i, image_inv _ hX hi hu⟩

end ScottishTwentyFive.Eventual.Rigid
end
