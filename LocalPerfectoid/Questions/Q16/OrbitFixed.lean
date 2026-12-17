module
public import LocalPerfectoid.Questions.Q16.OrbitCriterion

/-! # Orbit relations on a fixed atlas -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit
open CategoryTheory Opposite Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Type} [Group G] {X : Sheaf J (Type 1)} (ρ : G →* End X)
    {U V Z : C} {ι : Type} {A : ι → C}

/-- A single global lift is a special case of a local chart. -/
def single (v : represent J U ⟶ X) : Chart ρ U where
  sieve := ⊤
  cover := J.top_mem _
  x := fun f _ ↦ value (sectionMap J f ≫ v)
  compat := by
    intro V W f g _
    rw [← eq_iff, ← section_comp_assoc, value_comp]

theorem single_arrow (v : represent J U ⟶ X) :
    (single ρ v).arrow = v ≫ π ρ := by
  apply value.injective
  rw [Chart.value_arrow, post]
  have h := (single ρ v).res (𝟙 U) (show (⊤ : Sieve U) (𝟙 U) from trivial)
  change _ = (π ρ).hom.app (op U) (value (sectionMap J (𝟙 _) ≫ v)) at h
  rwa [section_id, Category.id_comp, op_id, (space ρ).obj.map_id, ConcreteCategory.id_apply] at h

/-- A fixed atlas contributes the sheaf union of the translated
relations. Equality is tested after a covering sieve of restrictions. -/
theorem single_match (v : represent J U ⟶ X) (w : represent J V ⟶ X)
    (u : Z ⟶ U) (t : Z ⟶ V) :
    (single ρ v).Match (single ρ w) u t ↔
      translates ρ (value (sectionMap J u ≫ v)) (value (sectionMap J t ≫ w)) ∈ J Z := by
  rw [Chart.match_iff, single_arrow, single_arrow, ← Category.assoc, ← Category.assoc,
    ← value.injective.eq_iff, post _ (π ρ), post _ (π ρ), eq_iff]

theorem single_covers (v : ∀ i, represent J (A i) ⟶ X) (h : Lifts A v) :
    Covers (fun i ↦ single ρ (v i)) := by
  intro U x R hR
  obtain ⟨S, hS, H⟩ := h U (value.symm x)
  refine J.superset_covering ?_ hS
  intro V f hf
  obtain ⟨i, g, hg⟩ := H V f hf
  apply hR V f i g trivial
  change translates ρ _ (value (sectionMap J g ≫ v i)) ∈ J V
  rw [← eq_iff, ← hg, value_comp, Equiv.apply_symm_apply]

end ScottishSixteen.Support.Orbit

namespace ScottishSixteen.Support.Perf
open CategoryTheory Site Orbit

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ι : Type} {A : ι → Aff p}

/-- Representability with pro-étale projections on any fixed atlas
suffices. No stability of the atlas under the action is required. -/
theorem Etale.fixed_atlas {X : Sheaf (proTopology p) (Type 1)} (ρ : G →* End X)
    (v : ∀ i, pRep p (A i) ⟶ X) [EffectiveEpiFamily (fun i ↦ pRep p (A i)) v]
    (h : ∀ i j, OrbitRelation (single ρ (v i)) (single ρ (v j))) :
    Etale.Diamond (Orbit.space ρ) :=
  (Etale.orbit_iff ρ).mpr ⟨ι, A, _, single_covers ρ v (Etale.lifts v), h⟩

theorem fixed_atlas {X : Sheaf (vTopology p) (Type 1)} (ρ : G →* End X)
    (v : ∀ i, vRep p (A i) ⟶ X) (hv : Perf.Covers A v)
    (h : ∀ i j, OrbitRelation (single ρ (v i)) (single ρ (v j))) :
    Diamond (Orbit.space ρ) :=
  (orbit_iff ρ).mpr ⟨ι, A, _, single_covers ρ v ((covers_iff_lifts v).mp hv), h⟩

end ScottishSixteen.Support.Perf
end
