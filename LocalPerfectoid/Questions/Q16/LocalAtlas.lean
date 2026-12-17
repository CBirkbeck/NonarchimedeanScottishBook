module
public import LocalPerfectoid.Questions.Q16.Orbit
public import Mathlib.CategoryTheory.EffectiveEpi.Basic

/-! # Effective epimorphic families from local lifting of sections -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit
open CategoryTheory Opposite Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  {X Y : Sheaf J (Type 1)} {ι : Type} {A : ι → C} {v : ∀ i, represent J (A i) ⟶ X}

theorem post {U : C} (a : represent J U ⟶ X) (m : X ⟶ Y) :
    value (a ≫ m) = m.hom.app (op U) (value a) := by
  unfold value
  rw [Equiv.trans_apply, Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
  rfl

/-- Local lifting tested on the actual arrows of a site. -/
def Lifts (A : ι → C) (v : ∀ i, represent J (A i) ⟶ X) : Prop :=
  ∀ (U : C) (a : represent J U ⟶ X), ∃ S : Sieve U, S ∈ J U ∧
    ∀ (V : C) (f : V ⟶ U), S f → ∃ i, ∃ b : V ⟶ A i, sectionMap J f ≫ a = sectionMap J b ≫ v i

namespace Lifts

variable (L : Lifts A v) (e : ∀ i, represent J (A i) ⟶ Y)
    (h : ∀ {W : Sheaf J (Type 1)} i j (u : W ⟶ represent J (A i)) (w : W ⟶ represent J (A j)),
      u ≫ v i = w ≫ v j → u ≫ e i = w ≫ e j)
include L h

theorem glue {U : C} (a : represent J U ⟶ X) :
    ∃! b : represent J U ⟶ Y, ∀ (V : C) (f : V ⟶ U) i (k : V ⟶ A i),
      sectionMap J f ≫ a = sectionMap J k ≫ v i → sectionMap J f ≫ b = sectionMap J k ≫ e i := by
  obtain ⟨S, hS, H⟩ := L U a
  choose j k hk using H
  let y : Presieve.FamilyOfElements Y.obj S.arrows :=
    fun V f hf ↦ value (sectionMap J (k V f hf) ≫ e (j V f hf))
  have hy : y.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W f g hf
    unfold y
    rw [← value_comp, section_comp_assoc]
    apply congrArg value
    apply h
    rw [← hk, ← section_comp_assoc, hk V f hf, section_comp_assoc]
  obtain ⟨t, ht, ht'⟩ := Y.property.isSheafFor _ hS y hy
  let b : represent J U ⟶ Y := value.symm t
  have hb (V : C) (f : V ⟶ U) (hf : S f) :
      sectionMap J f ≫ b = sectionMap J (k V f hf) ≫ e (j V f hf) := by
    apply value.injective
    rw [value_comp, show value b = t from value.apply_symm_apply _]
    exact ht f hf
  refine ⟨b, ?_, ?_⟩
  · intro V f i g hg
    apply value.injective
    apply (Y.property.isSheafFor _ (J.pullback_stable f hS)).isSeparatedFor.ext
    intro W l hl
    rw [← value_comp, ← value_comp, section_comp_assoc, section_comp_assoc, hb W _ hl]
    apply congrArg value
    apply h
    rw [← hk W (l ≫ f) hl, ← section_comp_assoc, hg, section_comp_assoc]
  · intro c hc
    apply value.injective
    rw [show value b = t from value.apply_symm_apply _]
    apply ht'
    intro V f hf
    rw [← value_comp, hc V f _ _ (hk V f hf)]

theorem descend : ∃! m : X ⟶ Y, ∀ i, v i ≫ m = e i := by
  have hh := fun (U : C) (x : represent J U ⟶ X) ↦ L.glue e h x
  unfold ExistsUnique at hh
  choose y hy hy' using hh
  have hn (U T : C) (s : T ⟶ U) (x : represent J U ⟶ X) :
      sectionMap J s ≫ y U x = y T (sectionMap J s ≫ x) := by
    apply hy'
    intro V t i g hg
    rw [section_comp_assoc] at hg ⊢
    exact hy U x V (t ≫ s) i g hg
  let d : X.obj ⟶ Y.obj := {
    app := fun U ↦ TypeCat.ofHom (fun b ↦ value (y U.unop (value.symm b)))
    naturality := by
      intro U T f
      apply ConcreteCategory.hom_ext
      intro x
      change value (y T.unop (value.symm (X.obj.map f x))) =
        Y.obj.map f (value (y U.unop (value.symm x)))
      have he : value.symm (X.obj.map f x) = sectionMap J f.unop ≫ value.symm x := by
        apply value.injective
        rw [Equiv.apply_symm_apply, value_comp, Equiv.apply_symm_apply]
        rfl
      rw [he, ← hn, value_comp]
      rfl }
  let m : X ⟶ Y := ⟨d⟩
  have hm (U : C) (x : represent J U ⟶ X) : x ≫ m = y U x := by
    apply value.injective
    rw [post]
    change value (y U (value.symm (value x))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨m, ?_, ?_⟩
  · intro i
    have he := hy _ (v i) _ (𝟙 _) i (𝟙 _) rfl
    rw [section_id, Category.id_comp, Category.id_comp] at he
    exact (hm _ _).trans he
  · intro b hb
    ext U x
    let a : represent J U.unop ⟶ X := value.symm x
    have he : a ≫ b = a ≫ m := by
      rw [hm]
      apply hy'
      intro V t i g hg
      rw [← Category.assoc, hg, Category.assoc, hb]
    have he' := congrArg value he
    rw [post, post] at he'
    unfold a at he'
    rwa [Equiv.apply_symm_apply] at he'

omit h in
theorem effective : EffectiveEpiFamily (fun i ↦ represent J (A i)) v where
  effectiveEpiFamily := ⟨{
    desc := fun e h ↦ (L.descend e h).exists.choose
    fac := fun e h ↦ (L.descend e h).exists.choose_spec
    uniq := fun e h _ hm ↦ (L.descend e h).unique hm (L.descend e h).exists.choose_spec
  }⟩

end Lifts
end ScottishSixteen.Support.Orbit
end
