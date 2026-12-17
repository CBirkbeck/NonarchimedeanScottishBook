module

public import LocalPerfectoid.Questions.Q16.SheafSheets

/-! # Descent for maps from associated representable sheaves -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Site

open CategoryTheory Opposite

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}

abbrev represent (J : GrothendieckTopology C) (X : C) := (sheaf J).obj (rep X)

theorem section_id (J : GrothendieckTopology C) (X : C) :
    sectionMap J (𝟙 X) = 𝟙 (represent J X) := by
  rw [sectionMap, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

@[reassoc]
theorem section_comp (J : GrothendieckTopology C) {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) :
    sectionMap J g ≫ sectionMap J f = sectionMap J (g ≫ f) := by
  rw [sectionMap, sectionMap, sectionMap, Functor.map_comp, Functor.map_comp]

variable {Y : Sheaf J (Type 1)} {X : C}

def value : (represent J X ⟶ Y) ≃ Y.obj.obj (op X) :=
  ((sheafificationAdjunction J (Type 1)).homEquiv (rep X) Y).trans uliftYonedaEquiv.{1}

theorem value_comp {Z : C} (g : Z ⟶ X) (a : represent J X ⟶ Y) :
    value (sectionMap J g ≫ a) = Y.obj.map g.op (value a) := by
  unfold value
  rw [Equiv.trans_apply, Equiv.trans_apply, sectionMap, Adjunction.homEquiv_naturality_left]
  exact (uliftYonedaEquiv_naturality _ g.op).symm

variable {ι : Type} {T : ι → C} (f : ∀ i, T i ⟶ X) (hf : Sieve.ofArrows T f ∈ J X)
include hf

theorem extend (a : ∀ i, represent J (T i) ⟶ Y)
    (ha : ∀ i j (W : C) (g : W ⟶ T i) (k : W ⟶ T j), g ≫ f i = k ≫ f j →
      sectionMap J g ≫ a i = sectionMap J k ≫ a j) :
    ∃! b : represent J X ⟶ Y, ∀ i, sectionMap J (f i) ≫ b = a i := by
  have sh := (Presieve.isSheafFor_arrows_iff Y.obj f).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (Y.property.isSheafFor _ hf))
  have hx : Presieve.Arrows.Compatible Y.obj f (fun i ↦ value (a i)) := by
    intro i j W g k h
    rw [← value_comp, ← value_comp, ha i j W g k h]
  obtain ⟨b, hb, hb'⟩ := sh _ hx
  refine ⟨value.symm b, ?_, ?_⟩
  · intro i
    apply value.injective
    rw [value_comp, Equiv.apply_symm_apply, hb]
  · intro c hc
    apply value.injective
    rw [Equiv.apply_symm_apply]
    apply hb'
    intro i
    rw [← value_comp, hc]

theorem cover_ext (a b : represent J X ⟶ Y)
    (h : ∀ i, sectionMap J (f i) ≫ a = sectionMap J (f i) ≫ b) : a = b := by
  have hx : ∀ i j (W : C) (g : W ⟶ T i) (k : W ⟶ T j), g ≫ f i = k ≫ f j →
      sectionMap J g ≫ sectionMap J (f i) ≫ b = sectionMap J k ≫ sectionMap J (f j) ≫ b := by
    intro i j W g k hk
    rw [section_comp_assoc, section_comp_assoc, hk]
  exact (extend f hf _ hx).unique h (fun _ ↦ rfl)

end ScottishSixteen.Support.Site
end
