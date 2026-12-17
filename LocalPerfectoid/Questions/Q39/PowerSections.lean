module

public import LocalPerfectoid.Questions.Q39.Power

/-! # Comparison of sections on a power of the blowup ideal

For a homeomorphism the stalks of a direct image are the stalks of
the original sheaf. Bijectivity of the maps at points therefore yields
bijectivity on all opens, in particular the intersections in a Čech cover.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine
open CategoryTheory TopologicalSpace Opposite Inverse
universe v

namespace GermMap

theorem app_bijective_of_homeomorph {X Y : TopCat.{v}} (f : Y ⟶ X)
    (hf : IsHomeomorph f) {F : Ab X} {G : Ab Y}
    (a : F ⟶ (push f).obj G) (ha : ∀ y, Function.Bijective (induced f a y)) (U : Opens X) :
    Function.Bijective (a.hom.app (op U)) := by
  apply TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective (X := X) a U
  intro x _
  obtain ⟨y, rfl⟩ := hf.surjective x
  have : IsIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{v} f G.obj y) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      (C := AddCommGrpCat.{v}) (f := f) (hf.homeomorph _).isInducing G.obj y
  exact Function.Bijective.of_comp_left (f := TopCat.Presheaf.stalkPushforward _ f G.obj y)
    (ha y) (ConcreteCategory.bijective_of_isIso _).injective

end GermMap

namespace Charts.Center.Fibre
open TauCeti.Huber

variable {B : Type v} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    {R : Subring B} {π : R} (hπ : IsPseudoUniformizer (π : B)) (ho : IsOpen (R : Set B))
    {i j : Model π} (n : ℕ)

/-- The glued map on sections is pointwise evaluation via the transition
on reduced local rings. -/
theorem transition_glue_app (h : j ≤ i) (U : Opens (Fibre i)) (s : sections n U) :
    (GermMap.glue _ _ (transition_local hπ ho n h)).hom.app (op U) s =
      sectionTransition hπ ho n h U s := by
  apply GermMap.section_ext (additiveSheaf n j) (pullOpenSet hπ ho h U)
  intro y hy
  refine (GermMap.germ_glue _ _ (transition_local hπ ho n h) U s y hy).trans ?_
  apply (identify n y).injective
  exact ((transitionStalk_apply hπ ho n h y _).trans
    (congrArg (transitionMod hπ ho n h y) (identify_germ n _ U hy s))).trans
    (identify_germ n y _ hy (sectionTransition hπ ho n h U s)).symm

/-- Bijectivity of the prescribed section transition on every open. -/
theorem power_sectionTransition (k : ℕ) (U : Opens (Fibre i)) :
    Function.Bijective (sectionTransition hπ ho n (i.power_le k) U) := by
  let f := step hπ ho (i.power_le k)
  let a := GermMap.glue _ _ (transition_local hπ ho n (i.power_le k))
  have hf : IsHomeomorph f := power_isHomeomorph hπ ho i k
  have ha : ∀ y, Function.Bijective (GermMap.induced (F := additiveSheaf n i)
      (G := additiveSheaf n (i.power k)) f a y) := by
    intro y
    change Function.Bijective (GermMap.induced _ (GermMap.glue _ _
      (transition_local hπ ho n (i.power_le k))) y)
    rw [GermMap.induced_glue]
    exact power_transitionStalk hπ ho n k y
  have he : sectionTransition hπ ho n (i.power_le k) U =
      fun s ↦ a.hom.app (op U) s :=
    funext fun s ↦ (transition_glue_app hπ ho n (i.power_le k) U s).symm
  rw [he]
  exact GermMap.app_bijective_of_homeomorph f hf a ha U

end Charts.Center.Fibre
end ScottishThirtyNine
end
