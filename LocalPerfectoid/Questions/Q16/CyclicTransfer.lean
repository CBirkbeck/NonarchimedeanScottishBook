module
public import LocalPerfectoid.Questions.Q16.PerfQuotient
public import LocalPerfectoid.Questions.Q16.ProCriterion
public import Mathlib.Data.ZMod.Basic

/-! # Moving explicit quotient examples from a basis to the full site -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit
open CategoryTheory Limits

variable {C C' : Type*} [Category* C] [Category* C']
    (D : ObjectProperty C) (D' : ObjectProperty C')

/-- A universal quotient by one arrow computes its ambient coequalizer. -/
def coeqIso {X Y : C} (s : X ⟶ X) (q : X ⟶ Y)
    (hq : UniversalQuotient (fun _ ↦ True) s q) [HasCoequalizer s (𝟙 _)] :
    coequalizer s (𝟙 _) ≅ Y := by
  let t := Cofork.ofπ (f := s) (g := 𝟙 X) q (hq.1.trans (Category.id_comp _).symm)
  have ht : IsColimit t := by
    apply Cofork.IsColimit.mk'
    intro r
    have h := hq.2 r.pt trivial r.π (r.condition.trans (Category.id_comp _))
    exact ⟨h.exists.choose, h.exists.choose_spec, fun he ↦ h.unique he h.exists.choose_spec⟩
  exact (colimit.isColimit _).coconePointUniqueUpToIso ht

/-- Both outcomes for the same action in an ambient category with a full
subcategory. Only the ambient colimit is presumed to exist. -/
def Outcomes {G : Type} [Group G] {X : C} (ρ : G →* End X) [HasColimit (SingleObj.functor ρ)]
    (a b : Prop) : Prop :=
  ∃ hX : D X, (D (colimit (SingleObj.functor ρ)) ↔ a) ∧
    (HasColimit (SingleObj.functor (restrict ρ hX)) ↔ b)

theorem Outcomes.transfer (e : C ≌ C') (h : ∀ X, D' X ↔ D (e.inverse.obj X))
    (hi : ∀ {Y Z : C} (_ : Y ≅ Z), D Z → D Y) {G : Type} [Group G]
    {X : C} {ρ : G →* End X} [HasColimit (SingleObj.functor ρ)]
    [HasColimit (SingleObj.functor (along e ρ))]
    {a b : Prop} (ho : Outcomes D ρ a b) : Outcomes D' (along e ρ) a b := by
  have h' (U : C) : D U ↔ D' (e.functor.obj U) :=
    (Iff.intro (hi (e.unitIso.app U).symm) (hi (e.unitIso.app U))).trans (h _).symm
  have hi' {Y Z : C'} (g : Y ≅ Z) (hz : D' Z) : D' Y :=
    (h Y).mpr (hi (e.inverse.mapIso g) ((h Z).mp hz))
  obtain ⟨hX, h₁, h₂⟩ := ho
  obtain ⟨p, q⟩ := Orbit.transfer D D' e h' hi' hX ρ
  exact ⟨(h' _).mp hX, p.symm.trans h₁, q.symm.trans h₂⟩

end ScottishSixteen.Support.Orbit
end
