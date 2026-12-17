module
public import LocalPerfectoid.Questions.Q16.CyclicTransfer
public import LocalPerfectoid.Questions.Q16.Involution

/-! # Involutions in a full subcategory -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit
open CategoryTheory Limits

local notation "G" => Multiplicative (ZMod 2)

variable {C : Type*} [Category* C] (D : ObjectProperty C)
    {X : D.FullSubcategory} (s : X ⟶ X) (hs : s.hom ≫ s.hom = 𝟙 X.obj)

theorem involution_restrict :
    restrict (involutionAction s.hom hs) X.property =
      involutionAction s (D.hom_ext hs) := by
  apply MonoidHom.ext
  intro g
  apply End.ext
  apply D.hom_ext
  change (involutionAction s.hom hs g).asHom =
    (involutionAction s (D.hom_ext hs) g).asHom.hom
  have h : ∀ g : G, g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
  rcases h g with rfl | rfl
  · rw [map_one, map_one]; rfl
  · rw [involutionAction_generator, involutionAction_generator]

/-- Compute both cyclic colimit tests from the involution. -/
theorem involution_outcomes (hi : ∀ {Y Z : C} (_ : Y ≅ Z), D Z → D Y)
    {Y : C} {q : X.obj ⟶ Y} (hq : UniversalQuotient (fun _ ↦ True) s.hom q)
    [HasCoequalizer s.hom (𝟙 _)] [HasColimit (SingleObj.functor (involutionAction s.hom hs))]
    {a b : Prop} (ha : D Y ↔ a) (hb : HasCoequalizer s (𝟙 _) ↔ b) :
    Outcomes D (involutionAction s.hom hs) a b := by
  refine ⟨X.property, ?_, ?_⟩
  · let e := involutionIso s.hom hs ≪≫ coeqIso s.hom q hq
    exact (Iff.intro (hi e.symm) (hi e)).trans ha
  · rw [involution_restrict D s hs, involution_colimit]
    exact hb

/-- A failed ambient test forces the action of the order-two group
to be faithful. -/
theorem cyclic_faithful (hi : ∀ {Y Z : C} (_ : Y ≅ Z), D Z → D Y)
    {X : C} (hX : D X) (ρ : G →* End X) [HasColimit (SingleObj.functor ρ)]
    (hf : ¬ D (colimit (SingleObj.functor ρ))) : Function.Injective ρ := by
  intro x y e
  by_contra ne
  have h : ∀ x y : G, x ≠ y → ∀ z : G, z = x ∨ z = y := by decide
  have hc (a b : G) : ρ a = ρ b := by
    rcases h x y ne a with rfl | rfl <;> rcases h _ _ ne b with rfl | rfl <;>
      first | rfl | exact e | exact e.symm
  have hρ (a : G) : (ρ a).asHom ≫ 𝟙 X = 𝟙 X := by
    rw [hc a 1, map_one, Category.comp_id]; rfl
  let H := colim ρ (𝟙 X) hρ fun _ t _ ↦
    ⟨t, Category.id_comp t, fun _ ht ↦ (Category.id_comp _).symm.trans ht⟩
  exact hf (hi ((colimit.isColimit _).coconePointUniqueUpToIso H) hX)

end ScottishSixteen.Support.Orbit
end
