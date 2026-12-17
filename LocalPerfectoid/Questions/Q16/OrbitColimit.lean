module
public import LocalPerfectoid.Questions.Q16.OrbitFixed
public import LocalPerfectoid.Questions.Q16.ResponseCriterion
public import Mathlib.CategoryTheory.SingleObj

/-! # Actual colimits of group actions in the category of diamonds -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit

open CategoryTheory Limits

section
variable {C : Type*} [Category* C] {G : Type} [Group G] {X : C} (ρ : G →* End X)
    {Y : C} (f : X ⟶ Y) (hf : ∀ g, (ρ g).asHom ≫ f = f)

def cocone (hf : ∀ g, (ρ g).asHom ≫ f = f) : Cocone (SingleObj.functor ρ) where
  pt := Y
  ι := SingleObj.natTrans f (fun g ↦ (hf g).trans (Category.comp_id f).symm)

theorem cocone_condition (s : Cocone (SingleObj.functor ρ)) (g : G) :
    (ρ g).asHom ≫ s.ι.app (SingleObj.star G) = s.ι.app (SingleObj.star G) :=
  s.w (show SingleObj.star G ⟶ SingleObj.star G from g)

def colim (hf : ∀ g, (ρ g).asHom ≫ f = f)
    (h : ∀ (Z : C) (t : X ⟶ Z), (∀ g, (ρ g).asHom ≫ t = t) →
      ∃! u : Y ⟶ Z, f ≫ u = t) : IsColimit (cocone ρ f hf) where
  desc s := (h s.pt (s.ι.app (SingleObj.star G)) (cocone_condition ρ s)).exists.choose
  fac s _ := (h s.pt (s.ι.app (SingleObj.star G)) (cocone_condition ρ s)).exists.choose_spec
  uniq s _ h' := (h s.pt _ (cocone_condition ρ s)).unique (h' (SingleObj.star G))
    (h s.pt _ (cocone_condition ρ s)).exists.choose_spec

variable {D : ObjectProperty C}

def restrict (hX : D X) : G →* End (⟨X, hX⟩ : D.FullSubcategory) where
  toFun g := End.of (ObjectProperty.homMk (ρ g).asHom)
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

end

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Type} [Group G] {X : Sheaf J (Type 1)}
    {D : ObjectProperty (Sheaf J (Type 1))} (ρ : G →* End X)

/-- The ambient sheaf quotient is a genuine colimit. -/
def sheafColimit : IsColimit (cocone ρ (π ρ) (invariant ρ)) :=
  colim ρ (π ρ) (invariant ρ) (fun _ t ht ↦ desc ρ t ht)

theorem quotient_iff (hX : D X) :
    HasColimit (SingleObj.functor (restrict ρ hX)) ↔ HasQuotient D ρ := by
  let R := restrict ρ hX
  constructor
  · intro H
    let Q := colimit.cocone (SingleObj.functor R)
    let q : Probe D ρ := {
      target := Q.pt.obj
      mem := Q.pt.property
      map := (Q.ι.app (SingleObj.star G)).hom
      invariant := fun g ↦ congrArg (fun m ↦ m.hom) (cocone_condition R Q g) }
    refine ⟨q, fun f ↦ ?_⟩
    let t : (⟨X, hX⟩ : D.FullSubcategory) ⟶ (⟨f.target, f.mem⟩ : D.FullSubcategory) :=
      ObjectProperty.homMk f.map
    let s := cocone R t (fun g ↦ D.hom_ext (f.invariant g))
    let c : IsColimit Q := colimit.isColimit _
    refine ⟨(c.desc s).hom, congrArg (fun m ↦ m.hom) (c.fac s (SingleObj.star G)), ?_⟩
    intro g hg
    let g' : Q.pt ⟶ s.pt := ObjectProperty.homMk g
    have he : g' = c.desc s := c.uniq s g' (fun _ ↦ D.hom_ext hg)
    exact congrArg (fun m ↦ m.hom) he
  · rintro ⟨q, hq⟩
    let t : (⟨X, hX⟩ : D.FullSubcategory) ⟶ (⟨q.target, q.mem⟩ : D.FullSubcategory) :=
      ObjectProperty.homMk q.map
    have ht : ∀ g, (R g).asHom ≫ t = t := fun g ↦ D.hom_ext (q.invariant g)
    refine HasColimit.mk ⟨_, colim R t ht ?_⟩
    intro Z u hu
    let f : Probe D ρ :=
      ⟨Z.obj, Z.property, u.hom, fun g ↦ congrArg (fun m ↦ m.hom) (hu g)⟩
    obtain ⟨g, hg, he⟩ := hq f
    exact ⟨ObjectProperty.homMk g, D.hom_ext hg, fun v hv ↦ D.hom_ext (he v.hom
      (congrArg (fun m ↦ m.hom) hv))⟩

theorem hasColimit_of_sheaf (hX : D X) (hQ : D (space ρ)) :
    HasColimit (SingleObj.functor (restrict ρ hX)) :=
  (quotient_iff ρ hX).mpr ⟨⟨space ρ, hQ, π ρ, invariant ρ⟩, fun f ↦ desc ρ f.map f.invariant⟩

end ScottishSixteen.Support.Orbit

namespace ScottishSixteen.Support.Perf
open CategoryTheory Limits Orbit

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

theorem Etale.colimit_iff {X : Sheaf (proTopology p) (Type 1)} (hX : Etale.Diamond X)
    (ρ : G →* End X) :
    HasColimit (SingleObj.functor (Orbit.restrict (D := Etale.Diamond) ρ hX)) ↔
      ResponseTest Etale.Diamond ρ :=
  (Orbit.quotient_iff ρ hX).trans (Etale.categorical_iff ρ)

theorem colimit_iff {X : Sheaf (vTopology p) (Type 1)} (hX : Diamond X) (ρ : G →* End X) :
    HasColimit (SingleObj.functor (Orbit.restrict (D := Diamond) ρ hX)) ↔
      ResponseTest Diamond ρ :=
  (Orbit.quotient_iff ρ hX).trans (categorical_iff ρ)

end ScottishSixteen.Support.Perf
end
