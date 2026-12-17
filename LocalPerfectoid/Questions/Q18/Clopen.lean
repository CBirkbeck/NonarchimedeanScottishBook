module

public import LocalPerfectoid.Questions.Q18.FullSite

/-! # Open and closed subspaces are finite étale -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory TopologicalSpace
open Patch

section
variable {Y Z : AdicSpace.{0}}

theorem iso_of_open_surj (f : Z ⟶ Y) [PreAdicSpace.IsOpenImmersion f.hom]
    (h : Function.Surjective f.hom.base) : IsIso f := by
  have he : Set.range f.hom.base = Set.range (𝟙 Y.obj : Y.obj ⟶ Y.obj).base :=
    (Set.range_eq_univ.mpr h).trans (Chart.id_range _).symm
  have : IsIso f.hom := by
    rw [← PreAdicSpace.IsOpenImmersion.isoOfRangeEq_hom_comp f.hom (𝟙 Y.obj) he]
    infer_instance
  have : IsIso (PreAdicSpace.isAdic.ι.map f) := by rw [ObjectProperty.ι_map]; infer_instance
  exact isIso_of_fully_faithful (ObjectProperty.ι PreAdicSpace.isAdic) f

theorem clopen_finite (Y : AdicSpace.{0}) (hY : Y.IsAnalytic) (U : Opens Y.obj)
    (h : IsClosed (U : Set Y.obj)) :
    AdicSpace.IsFiniteEtale (Y.ofRestrict U) := by
  let V : Opens Y.obj := ⟨(U : Set Y.obj)ᶜ, h.isOpen_compl⟩
  let f := Y.ofRestrict U
  have ht : ∀ W : Opens Y.obj, (Y.restrict W).IsAnalytic :=
    fun W ↦ IsAnalytic.of_isOpenImmersion (Y.ofRestrict W) hY
  have hd (W : Opens Y.obj) (hw : AdicSpace.IsFiniteEtale (restrictPreimage f W)) :
      AdicSpace.IsFiniteEtale (X := (Y.restrict U).restrict ((Opens.map f.hom.base).obj W))
        (Y := Y.restrict W) (ObjectProperty.homMk (f.hom.restrictPreimage W)) := by
    convert hw using 1
    apply InducedCategory.hom_ext
    exact (restrictPreimage_hom f W).symm
  refine IsFiniteEtale.of_iSup_eq_top (fun b : Bool ↦ if b then U else V) ?_ ?_
  · apply Opens.ext
    exact Set.eq_univ_iff_forall.mpr fun y ↦ Opens.mem_iSup.mpr (by
      by_cases hy : y ∈ U
      · exact ⟨true, hy⟩
      · exact ⟨false, hy⟩)
  · rintro (_ | _)
    · have : IsEmpty ((Y.restrict U).restrict ((Opens.map f.hom.base).obj V)).obj := by
        constructor
        intro z
        have hz : f.hom.base z.val ∈ V := Opens.mem_map.mp z.property
        exact hz ((ofRestrict_base_apply Y U z.val).symm ▸ z.val.property :
          f.hom.base z.val ∈ U)
      exact hd V (IsFiniteEtale.of_isEmpty (restrictPreimage f V) (ht V))
    · have : IsIso (restrictPreimage f U) := by
        apply iso_of_open_surj
        intro z
        have hz : z ∈ (Opens.map f.hom.base).obj U :=
          Opens.mem_map.mpr
          (by rw [show f = Y.ofRestrict U from rfl, ofRestrict_base_apply]; exact z.property)
        refine ⟨⟨z, hz⟩, ?_⟩
        exact (restrictPreimage_base_apply f U ⟨z, hz⟩).trans
          (Subtype.ext (ofRestrict_base_apply Y U z))
      exact hd U (isFiniteEtale_of_isIso (restrictPreimage f U) (ht U))

end
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

theorem composite (Y : Covers S) {Z : AdicSpace.{0}} (f : Z ⟶ Y.obj.left)
    (hf : AdicSpace.IsFiniteEtale f) : AdicSpace.IsFiniteEtale (f ≫ Y.obj.hom) := by
  obtain ⟨X, ⟨e⟩⟩ := Y.property
  let i : (adic S X.unop).left ≅ Y.obj.left := (Over.forget _).mapIso e
  have h : AdicSpace.IsFiniteEtale (f ≫ i.inv) :=
    (MorphismProperty.cancel_right_of_respectsIso (@AdicSpace.IsFiniteEtale) _ _).mpr hf
  obtain ⟨C, g, hg, k, hk⟩ := Chart.presentation (A := chart S X.unop) (f := f ≫ i.inv) h
  have hi : i.inv ≫ (adic S X.unop).hom = Y.obj.hom := Over.w e.inv
  rw [← hi, ← Category.assoc, ← MorphismProperty.cancel_left_of_respectsIso
    (@AdicSpace.IsFiniteEtale) k.hom, ← Category.assoc, hk, adic_hom, ← comapOfPair_comp]
  exact isFiniteEtale_comapOfPair _ _ _ (hg.comp (Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _))

end ScottishEighteen.Affinoid
end
