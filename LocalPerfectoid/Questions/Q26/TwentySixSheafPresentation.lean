module

public import LocalPerfectoid.Questions.Q26.TwentySixSheafColimit

/-!
# Problem 26. Presentations over a slice

When the structure ring has invertible restrictions to nonempty opens,
so does the underlying abelian sheaf of any presented module. The proof
uses coproducts and cokernels. Neither the generators nor the relations
need be finite.
-/

@[expose] public section

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite

namespace ScottishTwentySix

universe u

variable {X : TopCat.{u}} [IrreducibleSpace X] {W : Opens X}
  (R : Sheaf ((Opens.grothendieckTopology X).over W) RingCat.{u})
  (hR : ∀ (U V : Over W) (i : U ⟶ V), Nonempty U.left → IsIso (R.obj.map i.op))

include hR

omit [IrreducibleSpace X] in
theorem unit_restrictions :
    RigidRestrictions ((SheafOfModules.toSheaf R).obj (SheafOfModules.unit R)).obj := by
  intro U V i hU
  have := hR U V i hU
  exact (forget₂ RingCat AddCommGrpCat).map_isIso (R.obj.map i.op)

theorem free_restrictions (I : Type u) :
    RigidRestrictions ((SheafOfModules.toSheaf R).obj (SheafOfModules.free I)).obj := by
  exact RigidRestrictions.sheaf_colimit
    (isColimitOfPreserves (SheafOfModules.toSheaf R)
      (SheafOfModules.isColimitFreeCofan (R := R) I))
    (fun _ ↦ unit_restrictions R hR)

theorem presentation_restrictions {M : SheafOfModules.{u} R} (P : M.Presentation) :
    RigidRestrictions ((SheafOfModules.toSheaf R).obj M).obj := by
  refine RigidRestrictions.sheaf_colimit
    (isColimitOfPreserves (SheafOfModules.toSheaf R) P.isColimit) ?_
  intro j
  cases j
  · exact free_restrictions R hR P.relations.I
  · exact free_restrictions R hR P.generators.I

end ScottishTwentySix
