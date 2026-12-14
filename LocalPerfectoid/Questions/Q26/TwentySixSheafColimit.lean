module

public import LocalPerfectoid.Questions.Q26.TwentySixSheafOver
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

/-!
# Problem 26. Colimits of abelian sheaves on a slice

A diagram of abelian sheaves with invertible restrictions away from the
empty open has a sectionwise colimit on an irreducible space.
-/

@[expose] public section

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite

namespace ScottishTwentySix

universe u v w

variable {X : TopCat.{u}} {W : Opens X}
  {D : Type v} [Category.{w} D] [HasColimitsOfShape D AddCommGrpCat.{u}]

theorem RigidRestrictions.of_iso
    {F G : (Over W)ᵒᵖ ⥤ AddCommGrpCat.{u}} (h : RigidRestrictions F) (e : F ≅ G) :
    RigidRestrictions G := by
  intro U V i hU
  have := h U V i hU
  rw [← NatIso.naturality_1 e i.op]
  infer_instance

theorem RigidRestrictions.presheaf_colimit
    (F : D ⥤ (Over W)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (h : ∀ j, RigidRestrictions (F.obj j)) : RigidRestrictions (colimit F) := by
  intro U V i hU
  have : IsIso (Functor.whiskerLeft F ((evaluation _ _).map i.op)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun j ↦ h j U V i hU
  exact IsIso.of_isIso_fac_left (colimitObjIsoColimitCompEvaluation_inv_colimit_map F i.op)

theorem RigidRestrictions.sheaf_colimit [IrreducibleSpace X]
    {F : D ⥤ Sheaf ((Opens.grothendieckTopology X).over W) AddCommGrpCat.{u}}
    {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, RigidRestrictions (F.obj j).obj) : RigidRestrictions c.pt.obj := by
  let G := sheafToPresheaf ((Opens.grothendieckTopology X).over W) AddCommGrpCat.{u}
  let H := F ⋙ G
  have hH : RigidRestrictions (colimit H) := RigidRestrictions.presheaf_colimit H h
  have h0 : ∀ U : Over W, ¬ Nonempty U.left → IsZero ((colimit H).obj (op U)) := by
    intro U hu
    apply (IsZero.iff_id_eq_zero _).mpr
    apply colimit_obj_ext
    exact fun j ↦ (empty_value (F.obj j) U hu).eq_of_src _ _
  let c' : Cocone F :=
    { pt := ⟨colimit H, isSheaf_of_restrictions _ hH h0⟩
      ι :=
        { app := fun j ↦ ⟨colimit.ι H j⟩
          naturality := by
            intro j k f
            erw [Functor.const_obj_map, Category.comp_id]
            exact Sheaf.hom_ext (colimit.w H f) } }
  have hc' : IsColimit c' := isColimitOfReflects G (colimit.isColimit H)
  exact hH.of_iso (G.mapIso (hc'.coconePointUniqueUpToIso hc))

end ScottishTwentySix
