module

public import LocalPerfectoid.Questions.Q11.RigidFunctor
public import LocalPerfectoid.Questions.Q11.RigidLaurent
public import LocalPerfectoid.Questions.Q11.RigidSeparated

/-! # Local charts on semilinear tests of a Laurent atlas -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti AffinoidSubdomain CategoryTheory Aff

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {A : Aff K} {B : Aff L} {d : ℕ} (C : ℕ → Chart K d)

theorem pull_inequalities (D : Chart K d) (x : Disc K d →ₐ[K] A) (y : MaximalSpectrum A) :
    A.aff.maximalSpectrumComap x y ∈ D.points ↔
      y ∈ laurentDomain K (x ∘ D.f) (x ∘ D.g) := by
  simp only [Chart.points, mem_laurentDomain,
    IsAffinoidAlgebra.pointNorm_maximalSpectrumComap, Function.comp_apply]

theorem finite_tests (α : Across A B) (x : (family C).obj A) :
    ∃ N : ℕ, ∀ z : MaximalSpectrum B, ∃ i : Fin (N + 1),
      z ∈ laurentDomain L (α.hom ∘ x.val ∘ (C i).f) (α.hom ∘ x.val ∘ (C i).g) := by
  obtain ⟨N, hN⟩ := (lifts_iff A.aff).mp x.property
  refine ⟨N, α.cover (fun i : Fin (N + 1) ↦ x.val ∘ (C i).f)
    (fun i ↦ x.val ∘ (C i).g) ?_⟩
  intro y
  obtain ⟨i, hi, h⟩ := hN y
  exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, (pull_inequalities (C i) x.val y).mp h⟩

theorem pull_factor (D : Chart K d) (x : Disc K d →ₐ[K] A) :
    ∃ g : D.Ring →ₐ[K] laurent (x ∘ D.f) (x ∘ D.g),
      (toLaurent (x ∘ D.f) (x ∘ D.g)).comp x = g.comp D.inclusion := by
  have h := toLaurent_subdomain (x ∘ D.f) (x ∘ D.g)
  refine ⟨_, (D.subdomain.lift_comp h.isAffinoidAlgebra
    ((toLaurent (x ∘ D.f) (x ∘ D.g)).comp x) ?_).symm⟩
  rw [A.aff.maximalSpectrumComap_comp h.isAffinoidAlgebra]
  rintro _ ⟨y, rfl⟩
  exact (pull_inequalities _ _ _).mpr (h.range_maximalSpectrumComap_subset ⟨y, rfl⟩)

theorem laurent_across (α : Across A B) {r s : ℕ} (f : Fin r → A) (g : Fin s → A) :
    let W := ofMap (toLaurent_subdomain (α.hom ∘ f) (α.hom ∘ g))
    ∃ β : Across (laurent f g) (piece (A := B) W),
      α.post (E := piece (A := B) W) W.toSections = β.pre (D := A) (toLaurent f g) := by
  obtain ⟨δ, hδ⟩ := α.laurent_map f g
  let W := ofMap (toLaurent_subdomain (α.hom ∘ f) (α.hom ∘ g))
  have hw : IsAffinoidSubdomainMap (toLaurent (α.hom ∘ f) (α.hom ∘ g))
      (W : Set (MaximalSpectrum B)) := by
    rw [show W = ofMap _ from rfl, coe_ofMap]
    exact toLaurent_subdomain _ _
  let e := W.sectionsAlgEquiv hw
  refine ⟨δ.post (E := piece (A := B) W) e.symm.toAlgHom, Across.ext fun a ↦ ?_⟩
  exact ((congrArg e.symm (hδ a)).trans (W.sectionsAlgEquiv_symm_apply hw (α.hom a))).symm

variable (L) in
theorem test_cover : (atlas C).TestCover L := by
  intro A B α x
  let y : (family C).obj A := x
  obtain ⟨N, hN⟩ := finite_tests C α y
  let f (i : Fin (N + 1)) := y.val ∘ (C i).f
  let g (i : Fin (N + 1)) := y.val ∘ (C i).g
  let W (i : Fin (N + 1)) := ofMap (toLaurent_subdomain (α.hom ∘ f i) (α.hom ∘ g i))
  refine ⟨_, inferInstance, W, ?_, fun i ↦ ?_⟩
  · intro z
    obtain ⟨i, hi⟩ := hN z
    exact ⟨i, (mem_ofMap _ _).mpr hi⟩
  · obtain ⟨β, hβ⟩ := laurent_across α (f i) (g i)
    obtain ⟨k, hk⟩ := pull_factor (C i) y.val
    exact ⟨laurent (f i) (g i), i, toLaurent (f i) (g i), k, β, hβ, Subtype.ext hk⟩

end ScottishEleven.Rigid
end
