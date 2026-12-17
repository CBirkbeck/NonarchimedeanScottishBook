module
public import LocalPerfectoid.Questions.Q16.LeastFixed
public import Mathlib.CategoryTheory.Sites.Limits

/-! # Two quotient criteria for arbitrary group actions on diamonds -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf
open CategoryTheory Limits Site Orbit

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

theorem Etale.diamond_iso {Y Z : Sheaf (proTopology p) (Type 1)}
    (e : Y ≅ Z) (h : Etale.Diamond Z) : Etale.Diamond Y := by
  obtain ⟨ι, A, v, hv, h⟩ := h
  refine ⟨ι, A, _, ((Etale.lifts v).post_epi e.inv).effective, fun i j ↦ ?_⟩
  simpa only [Etale.Kernel, ← Category.assoc, cancel_mono] using h i j

theorem diamond_iso {Y Z : Sheaf (vTopology p) (Type 1)}
    (e : Y ≅ Z) (h : Diamond Z) : Diamond Y := by
  obtain ⟨ι, A, v, hv, h⟩ := h
  refine ⟨ι, A, _, (covers_iff_lifts _).mpr
    (((covers_iff_lifts v).mp hv).post_epi e.inv), fun i j ↦ ?_⟩
  simpa only [DiamondRelation, ← Category.assoc, cancel_mono] using h i j

/-- Hansen's two questions for the pro-étale sheaf category. The first
equivalence tests the ambient sheaf colimit. The second tests existence
of a colimit in the full subcategory of diamonds. The last equivalence
detects those categorical quotients that are sheaf epimorphisms. -/
theorem Etale.quotient_tests {X : Sheaf (proTopology p) (Type 1)} (hX : Etale.Diamond X)
    (ρ : G →* End X) :
    (Etale.Diamond (colimit (SingleObj.functor ρ)) ↔ OrbitTest ρ) ∧
    (HasColimit (SingleObj.functor (Orbit.restrict (D := Etale.Diamond) ρ hX)) ↔
      ResponseTest Etale.Diamond ρ) ∧
    (OrbitTest ρ → HasColimit (SingleObj.functor (Orbit.restrict (D := Etale.Diamond) ρ hX))) ∧
    (Etale.Diamond (Least.space Etale.Diamond ρ) ↔
      HasColimit (SingleObj.functor (Orbit.restrict (D := Etale.Diamond) ρ hX)) ∧
        Least.Generated Etale.Diamond ρ) := by
  let e : colimit (SingleObj.functor ρ) ≅ Orbit.space ρ :=
    (colimit.isColimit _).coconePointUniqueUpToIso (Orbit.sheafColimit ρ)
  refine ⟨Iff.trans ⟨Etale.diamond_iso e.symm, Etale.diamond_iso e⟩ (Etale.orbit_iff ρ),
    Etale.colimit_iff hX ρ, fun h ↦ Orbit.hasColimit_of_sheaf ρ hX ((Etale.orbit_iff ρ).mpr h), ?_⟩
  rw [Orbit.quotient_iff]
  exact Least.least_iff _ _ (fun e ↦ Etale.diamond_iso e)

/-- The analogous criteria in v-sheaves. -/
theorem quotient_tests {X : Sheaf (vTopology p) (Type 1)} (hX : Diamond X)
    (ρ : G →* End X) :
    (Diamond (colimit (SingleObj.functor ρ)) ↔ OrbitTest ρ) ∧
    (HasColimit (SingleObj.functor (Orbit.restrict (D := Diamond) ρ hX)) ↔
      ResponseTest Diamond ρ) ∧
    (OrbitTest ρ → HasColimit (SingleObj.functor (Orbit.restrict (D := Diamond) ρ hX))) ∧
    (Diamond (Least.space Diamond ρ) ↔
      HasColimit (SingleObj.functor (Orbit.restrict (D := Diamond) ρ hX)) ∧
        Least.Generated Diamond ρ) := by
  let e : colimit (SingleObj.functor ρ) ≅ Orbit.space ρ :=
    (colimit.isColimit _).coconePointUniqueUpToIso (Orbit.sheafColimit ρ)
  refine ⟨Iff.trans ⟨diamond_iso e.symm, diamond_iso e⟩ (orbit_iff ρ),
    colimit_iff hX ρ, fun h ↦ Orbit.hasColimit_of_sheaf ρ hX ((orbit_iff ρ).mpr h), ?_⟩
  rw [Orbit.quotient_iff]
  exact Least.least_iff _ _ (fun e ↦ diamond_iso e)

end ScottishSixteen.Support.Perf
end
