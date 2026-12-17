module
public import LocalPerfectoid.Questions.Q16.Least
public import LocalPerfectoid.Questions.Q16.ResponseAtlas
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-! # The least-kernel test on a fixed atlas -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit.Least
open CategoryTheory Opposite Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Type} [Group G] {X : Sheaf J (Type 1)}
    {D : Sheaf J (Type 1) → Prop} {ρ : G →* End X}
    {ι : Type} {A : ι → C} (v : ∀ i, represent J (A i) ⟶ X)

/-- Equality of two chart lifts after a given map implies equality
after all invariant maps. -/
def OnAtlas (q : Probe D ρ) : Prop :=
  ∀ (i j : ι) (Z : C) (a : Z ⟶ A i) (b : Z ⟶ A j),
    sectionMap J a ≫ v i ≫ q.map = sectionMap J b ≫ v j ≫ q.map →
    ∀ f : Probe D ρ, sectionMap J a ≫ v i ≫ f.map = sectionMap J b ≫ v j ≫ f.map

theorem onAtlas_iff (L : Lifts A v) (q : Probe D ρ) :
    OnAtlas v q ↔ Minimal q := by
  constructor
  · intro h Z x y he f
    obtain ⟨S, hS, H⟩ := L Z.unop (value.symm x)
    obtain ⟨T, hT, K⟩ := L Z.unop (value.symm y)
    apply (f.target.property.isSheafFor _ (J.intersection_covering hS hT)).isSeparatedFor.ext
    intro V u hu
    obtain ⟨i, a, ha⟩ := H V u hu.1
    obtain ⟨j, b, hb⟩ := K V u hu.2
    have hh (g : Probe D ρ) :
        sectionMap J a ≫ v i ≫ g.map = sectionMap J b ≫ v j ≫ g.map ↔
          g.target.obj.map u.op (g.map.hom.app Z x) = g.target.obj.map u.op
          (g.map.hom.app Z y) := by
      rw [← Category.assoc, ← Category.assoc, ← ha, ← hb, Category.assoc, Category.assoc,
        ← value.injective.eq_iff, value_comp, value_comp, post, post, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    exact (hh f).mp (h i j V a b ((hh q).mpr (congrArg (q.target.obj.map u.op) he)) f)
  · intro h i j Z a b he f
    rw [← Category.assoc, ← Category.assoc, ← value.injective.eq_iff, post, post] at he ⊢
    exact h (op Z) _ _ he f

theorem universal_iff (L : Lifts A v) (q : Probe D ρ) [Epi q.map] :
    (∀ f : Probe D ρ, ∃! g : q.target ⟶ f.target, q.map ≫ g = f.map) ↔ OnAtlas v q :=
  (minimal_iff q).symm.trans (onAtlas_iff v L q).symm

/-- All coherent families are locally evaluations at sections of the source. -/
def Generated (D : Sheaf J (Type 1) → Prop) (ρ : G →* End X) : Prop :=
  ∀ (U : C) (z : Response D ρ U), ∃ S : Sieve U, S ∈ J U ∧
    ∀ (V : C) (u : V ⟶ U), S u → ∃ x : X.obj.obj (op V), z.res u = Response.taut x

theorem generated_iff (q : Probe D ρ)
    (h : ∀ f : Probe D ρ, ∃! g : q.target ⟶ f.target, q.map ≫ g = f.map) :
    Generated D ρ ↔ Epi q.map := by
  rw [← Sheaf.isLocallySurjective_iff_epi]
  constructor
  · intro H
    constructor
    intro U y
    obtain ⟨z, hz⟩ := (q.bijective h U).surjective y
    obtain ⟨S, hS, hz'⟩ := H U z
    refine J.superset_covering ?_ hS
    intro V u hu
    obtain ⟨x, hx⟩ := hz' V u hu
    refine ⟨x, ?_⟩
    change q.map.hom.app _ x = q.target.obj.map u.op y
    rw [← hz]
    exact congrArg (fun s ↦ s.get q) hx.symm
  · intro H U z
    have : Presheaf.IsLocallySurjective J q.map.hom := H
    refine ⟨_, Presheaf.imageSieve_mem J q.map.hom (z.get q), ?_⟩
    rintro V u ⟨x, hx⟩
    exact ⟨x, (q.bijective h V).injective hx.symm⟩

theorem least_iff (D : Sheaf J (Type 1) → Prop) (ρ : G →* End X)
    (hiso : ∀ {Y Z : Sheaf J (Type 1)} (_ : Y ≅ Z), D Z → D Y) :
    D (space D ρ) ↔ HasQuotient D ρ ∧ Generated D ρ := by
  constructor
  · intro h
    let q : Probe D ρ := ⟨space D ρ, h, π D ρ, invariant D ρ⟩
    have hq : ∀ f : Probe D ρ, ∃! g : q.target ⟶ f.target, q.map ≫ g = f.map :=
      fun f ↦ ⟨evaluate f, fac f, fun _ hg ↦ (cancel_epi (π D ρ)).mp (hg.trans (fac f).symm)⟩
    exact ⟨⟨q, hq⟩, (generated_iff q hq).mpr (inferInstanceAs (Epi (π D ρ)))⟩
  · rintro ⟨⟨q, hq⟩, h⟩
    have : Epi q.map := (generated_iff q hq).mp h
    have := iso_of_minimal q ((minimal_iff q).mpr hq)
    exact hiso (asIso (evaluate q)) q.mem

/-- The existence of a least kernel, allowing arbitrary invariant
maps into the target category, is exactly embeddability of the
least-relation quotient in a target. No image theorem is used. -/
theorem embeds_iff (D : Sheaf J (Type 1) → Prop) (ρ : G →* End X) (L : Lifts A v) :
    (∃ Y : Sheaf J (Type 1), D Y ∧ ∃ m : space D ρ ⟶ Y, Mono m) ↔
      ∃ q : Probe D ρ, OnAtlas v q := by
  constructor
  · rintro ⟨Y, hY, m, hm⟩
    let q : Probe D ρ := ⟨Y, hY, π D ρ ≫ m, fun g ↦ by rw [← Category.assoc, invariant]⟩
    refine ⟨q, ?_⟩
    intro i j Z a b h f
    have hs : sectionMap J a ≫ v i ≫ π D ρ = sectionMap J b ≫ v j ≫ π D ρ := by
      apply (cancel_mono m).mp
      simp only [Category.assoc]
      exact h
    rw [← fac f]
    simpa only [Category.assoc] using congrArg (fun u ↦ u ≫ evaluate f) hs
  · rintro ⟨q, h⟩
    exact ⟨q.target, q.mem, evaluate q, ((onAtlas_iff v L q).mp h).mono⟩

/-- For classes closed under subobjects the least-kernel test is
unconditional on the quotient map. In the v-topology the corresponding
geometric closure theorem is Scholze, Proposition 11.10. -/
theorem quotient_iff_least (D : ObjectProperty (Sheaf J (Type 1))) [D.IsClosedUnderSubobjects]
    (ρ : G →* End X) (L : Lifts A v) :
    HasQuotient D ρ ↔ ∃ q : Probe D ρ, OnAtlas v q := by
  constructor
  · rintro ⟨q, h⟩
    exact ⟨q, (onAtlas_iff v L q).mpr (necessary q h)⟩
  · intro h
    obtain ⟨Y, hY, m, hm⟩ := (embeds_iff v D ρ L).mpr h
    exact quotient (D.prop_of_mono m hY)

end ScottishSixteen.Support.Orbit.Least
end
