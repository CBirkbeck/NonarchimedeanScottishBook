module
public import LocalPerfectoid.Questions.Q16.Orbit

/-! # Local representatives for an orbit atlas -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit
open CategoryTheory Opposite Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Type} [Group G] {X : Sheaf J (Type 1)} (ρ : G →* End X)

/-- A candidate chart consists entirely of local sections of the original
sheaf. Compatibility is required only up to local group elements. -/
structure Chart (U : C) where
  sieve : Sieve U
  cover : sieve ∈ J U
  x : ∀ {V : C} (f : V ⟶ U), sieve f → X.obj.obj (op V)
  compat : ∀ {V W : C} (f : V ⟶ U) (g : W ⟶ V) (hf : sieve f),
    translates ρ (x (g ≫ f) (sieve.downward_closed hf g)) (X.obj.map g.op (x f hf)) ∈ J W

variable {ρ} {U V Z : C}

namespace Chart

variable (s : Chart ρ U) (t : Chart ρ V)

/-- On every common refinement the representatives must be locally translates. -/
def Match (u : Z ⟶ U) (v : Z ⟶ V) : Prop :=
  ∀ {W : C} (k : W ⟶ Z) (hu : s.sieve (k ≫ u)) (hv : t.sieve (k ≫ v)),
    translates ρ (s.x _ hu) (t.x _ hv) ∈ J W

theorem amalgamate :
    ∃! z : (space ρ).obj.obj (op U), ∀ {V : C} (f : V ⟶ U) (hf : s.sieve f),
      (space ρ).obj.map f.op z = (π ρ).hom.app (op V) (s.x f hf) := by
  let a : Presieve.FamilyOfElements (space ρ).obj s.sieve.arrows :=
    fun V f hf ↦ (π ρ).hom.app (op V) (s.x f hf)
  have ha : a.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W f g hf
    exact ((eq_iff ρ _ _).mpr (s.compat f g hf)).trans
      ((π ρ).hom.naturality_apply g.op (s.x f hf))
  exact (space ρ).property.isSheafFor _ s.cover a ha

def val : (space ρ).obj.obj (op U) := s.amalgamate.exists.choose

theorem res {V : C} (f : V ⟶ U) (hf : s.sieve f) :
    (space ρ).obj.map f.op s.val = (π ρ).hom.app (op V) (s.x f hf) :=
  s.amalgamate.exists.choose_spec f hf

def arrow : represent J U ⟶ space ρ := value.symm s.val

theorem value_arrow : value s.arrow = s.val := value.apply_symm_apply _

theorem match_iff (u : Z ⟶ U) (v : Z ⟶ V) :
    s.Match t u v ↔ sectionMap J u ≫ s.arrow = sectionMap J v ≫ t.arrow := by
  rw [← value.injective.eq_iff, value_comp, value_comp, value_arrow, value_arrow]
  have h (W : C) (k : W ⟶ Z) (hu : s.sieve (k ≫ u)) (hv : t.sieve (k ≫ v)) :
      (space ρ).obj.map k.op ((space ρ).obj.map u.op s.val) =
        (space ρ).obj.map k.op ((space ρ).obj.map v.op t.val) ↔
      translates ρ (s.x _ hu) (t.x _ hv) ∈ J W := by
    rw [← eq_iff, ← s.res _ hu, ← t.res _ hv, op_comp, op_comp,
      Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
  constructor
  · intro hm
    apply ((space ρ).property.isSheafFor _
      (J.intersection_covering (J.pullback_stable u s.cover)
        (J.pullback_stable v t.cover))).isSeparatedFor.ext
    intro W k hk
    exact (h W k hk.1 hk.2).mpr (hm k hk.1 hk.2)
  · intro he W k hu hv
    exact (h W k hu hv).mp (congrArg ((space ρ).obj.map k.op) he)

/-- Every section of the orbit sheaf comes from local representatives. -/
theorem exists_chart (a : represent J U ⟶ space ρ) : ∃ s : Chart ρ U, s.arrow = a := by
  let S := Presheaf.imageSieve (π ρ).hom (value a)
  have : Presheaf.IsLocallySurjective J (π ρ).hom :=
    (Sheaf.isLocallySurjective_iff_epi (π ρ)).mpr inferInstance
  have hS : S ∈ J U := Presheaf.imageSieve_mem J (π ρ).hom (value a)
  have lift (V : C) (f : V ⟶ U) (hf : S f) :
      ∃ x : X.obj.obj (op V), (π ρ).hom.app _ x = (space ρ).obj.map f.op (value a) := hf
  choose x hx using lift
  let s : Chart ρ U := {
    sieve := S
    cover := hS
    x := fun {V} ↦ x V
    compat := by
      intro V W f g hf
      rw [← eq_iff, hx, (π ρ).hom.naturality_apply, hx, op_comp, Functor.map_comp,
        ConcreteCategory.comp_apply] }
  refine ⟨s, value.injective ?_⟩
  rw [value_arrow]
  apply ((space ρ).property.isSheafFor _ s.cover).isSeparatedFor.ext
  intro V f hf
  exact (s.res f hf).trans (hx V f hf)

end Chart
end ScottishSixteen.Support.Orbit
end
