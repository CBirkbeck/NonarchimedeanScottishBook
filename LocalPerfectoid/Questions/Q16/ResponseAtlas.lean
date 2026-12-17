module
public import LocalPerfectoid.Questions.Q16.Evaluation

/-! # Transfer of atlas data along coherent families -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit
open CategoryTheory Opposite Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Type} [Group G] {X Y : Sheaf J (Type 1)}
    {D : Sheaf J (Type 1) → Prop} {ρ : G →* End X}
    {ι : Type} {A : ι → C}

/-- The relation of a pair of charts is determined by evaluating in
every target. -/
structure Realization (D : Sheaf J (Type 1) → Prop) (ρ : G →* End X)
    (Y : Sheaf J (Type 1)) where
  e : ∀ U, Response D ρ U ≃ (represent J U ⟶ Y)
  natural : ∀ {U V : C} (u : V ⟶ U) (x : Response D ρ U),
    e V (x.res u) = sectionMap J u ≫ e U x

namespace Realization

def ofQuotient (q : Probe D ρ)
    (h : ∀ f : Probe D ρ, ∃! g : q.target ⟶ f.target, q.map ≫ g = f.map) :
    Realization D ρ q.target where
  e U := (Equiv.ofBijective _ (q.bijective h U)).trans value.symm
  natural := by
    intro U V u x
    apply value.injective
    rw [value_comp, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    rfl

def canonical (D : Sheaf J (Type 1) → Prop) (ρ : G →* End X)
    [∀ U, Small.{1} (Response D ρ U)] : Realization D ρ (Response.model D ρ) where
  e U := (Response.pack D ρ U).trans (value (Y := Response.model D ρ) (X := U)).symm
  natural := by
    intro U V u x
    apply value.injective
    rw [value_comp, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    apply (Response.pack D ρ V).symm.injective
    change _ = (Response.pack D ρ V).symm ((Response.table D ρ).map u.op (Response.pack D ρ U x))
    rw [Equiv.symm_apply_apply, Response.unpack_map, Equiv.symm_apply_apply]

variable (r : Realization D ρ Y)

theorem pair {U V W : C} (x : Response D ρ U) (y : Response D ρ V)
    (u : W ⟶ U) (v : W ⟶ V) :
    x.res u = y.res v ↔ sectionMap J u ≫ r.e U x = sectionMap J v ≫ r.e V y := by
  rw [← r.natural, ← r.natural, (r.e W).injective.eq_iff]

theorem covers (s : ∀ i, Response D ρ (A i)) :
    Response.Covers s ↔ Lifts A (fun i ↦ r.e _ (s i)) := by
  constructor
  · intro H U a
    obtain ⟨x, rfl⟩ := (r.e U).surjective a
    obtain ⟨S, hS, h⟩ := H U x
    refine ⟨S, hS, fun V u hu ↦ ?_⟩
    obtain ⟨i, t, ht⟩ := h V u hu
    exact ⟨i, t, (r.pair _ _ u t).mp ht⟩
  · intro H U x
    obtain ⟨S, hS, h⟩ := H U (r.e U x)
    refine ⟨S, hS, fun V u hu ↦ ?_⟩
    obtain ⟨i, t, ht⟩ := h V u hu
    exact ⟨i, t, (r.pair _ _ u t).mpr ht⟩

end Realization
end ScottishSixteen.Support.Orbit
end
