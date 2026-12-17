module
public import LocalPerfectoid.Questions.Q16.PerfCompare
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Restriction of the two quotient problems along an equivalence -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit
open CategoryTheory Limits

variable {C D : Type*} [Category* C] [Category* D]
    (P : ObjectProperty C) (Q : ObjectProperty D) (e : C ≌ D)
    (h : ∀ X, P X ↔ Q (e.functor.obj X))
    (hi : ∀ {Y Z : D} (_ : Y ≅ Z), Q Z → Q Y)
    {G : Type} [Group G] {X : C}

def subfunctor (h : ∀ X, P X ↔ Q (e.functor.obj X)) :
    P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ e.functor) (fun X ↦ (h _).mp X.property)

include hi in
theorem subequivalence : (subfunctor P Q e h).IsEquivalence := by
  unfold subfunctor
  have H : (Q.lift (P.ι ⋙ e.functor) (fun X ↦ (h _).mp X.property)).EssSurj := by
    constructor
    intro Y
    let T : P.FullSubcategory := ⟨e.inverse.obj Y.obj, (h _).mpr
      (hi (e.counitIso.app Y.obj) Y.property)⟩
    exact ⟨T, ⟨Q.isoMk (e.counitIso.app Y.obj)⟩⟩
  exact {}

/-- Restrict the action along the comparison equivalence. -/
def along (ρ : G →* End X) : G →* End (e.functor.obj X) :=
  (e.functor.mapEnd X).comp ρ

include h hi in
theorem transfer (hX : P X) (ρ : G →* End X)
    [HasColimit (SingleObj.functor ρ)] [HasColimit (SingleObj.functor (along e ρ))] :
    (P (colimit (SingleObj.functor ρ)) ↔ Q (colimit (SingleObj.functor (along e ρ)))) ∧
    (HasColimit (SingleObj.functor (restrict ρ hX)) ↔
      HasColimit (SingleObj.functor (restrict (along e ρ) ((h _).mp hX)))) := by
  constructor
  · let α : e.functor.obj (colimit (SingleObj.functor ρ)) ≅
        colimit (SingleObj.functor (along e ρ)) := preservesColimitIso e.functor
          (SingleObj.functor ρ)
    exact (h _).trans ⟨hi α.symm, hi α⟩
  · have := subequivalence P Q e h hi
    let F := SingleObj.functor (restrict ρ hX)
    change HasColimit F ↔ HasColimit (F ⋙ subfunctor P Q e h)
    exact ⟨fun _ ↦ Adjunction.hasColimit_comp_equivalence F _,
      fun _ ↦ Adjunction.hasColimit_of_comp_equivalence F (subfunctor P Q e h)⟩

end ScottishSixteen.Support.Orbit
end
