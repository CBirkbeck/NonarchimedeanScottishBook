module
public import LocalPerfectoid.Questions.Q25.PerfectOpen
public import LocalPerfectoid.Questions.Q25.PeriodicAtlas

/-! # Perfectoid space criterion for periodic affinoid covers -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local

variable {X Y Z : PreAdicSpace.{0}} (p : ℕ) [Fact p.Prime]

/-- Perfectoidness of an ambient space supplies all pathwise approximations
in a locally approximable uniform atlas. The two covers can be unrelated. -/
theorem powers_of_open {A : Type} [NormedCommRing A] [IsUltrametricDist A]
    [CompleteSpace A] [IsTateRing A] (f : A →+* A) (e : Y ≃ₜ Isometric.compatible f)
    (a : ℕ → A →+* SpaceSections Y) (h : UniformAtlas f Y e a)
    (j : Y ⟶ Z) [IsOpenImmersion j] (hz : IsPerfectoidSpace p Z) :
    PathPowers f p := by
  intro x b m
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨B, _, _, _, _, _, _, _, _, S, hS, Q, hQ, w, P, v, hc, hp, hw, ⟨z, rfl⟩, hv, he, _, hl⟩ :=
    h y
  have hz' := perfectAt_open S hS Q hQ p (w ≫ j) hz z
  obtain ⟨n, u, t, ht⟩ := residue_power S hS Q hQ P v hc hp f hv p hl z hz' b m
  have h₀ (i : ℕ) : v i ((f ^ i) b) = v 0 b := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ']; exact (hv i _).trans ih
  refine ⟨n, u, t, ?_⟩
  rw [he, valuation_lt_iff, comap_vlt, ← valuation_lt_iff, map_sub, map_mul, h₀, map_pow, map_pow]
  exact ht

variable {F : X ⟶ X} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsPerfectoidField p K] (r : ReturnChart F K) (T : PathCone F Y)

section Single

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [IsTateRing A]
    [CompleteSpace A] [NormedAlgebra K A] [Nontrivial A] (hA : IsAffinoidAlgebra K A)
    (f : A →ₐ[K] A) (hf : f.Finite) (e : Y ≃ₜ Isometric.compatible f.toRingHom)
    (a : ℕ → A →+* SpaceSections Y) (ha : UniformAtlas f.toRingHom Y e a)

include hf ha in
theorem affinoid_of_space (hY : IsPerfectoidSpace p Y) :
    Condition hA f p ∧ IsPerfectoidAffinoid p Y ∧ Dense (⋃ i, Set.range (a i)) := by
  have h := (path_iff hA f hf p).mp (powers_of_open p _ _ _ ha (𝟙 _) hY)
  exact ⟨h, uniform_affinoid _ _ _ _ _ hY.2.1.isSheafy ha
    ((Stable.affinoid_iff p hA f hf).mpr h)⟩

include hf ha in
theorem space_iff (hY : isSheafy Y) : IsPerfectoidSpace p Y ↔ Condition hA f p := by
  refine ⟨fun h ↦ (affinoid_of_space p hA f hf e a ha h).1, fun h ↦ ?_⟩
  obtain ⟨C, _, _, _, _, _, _, _, hC, S, hS, Q, hQ, ⟨φ⟩⟩ :=
    (uniform_affinoid _ _ _ _ _ hY ha ((Stable.affinoid_iff p hA f hf).mpr h)).1
  have h' : isAffinoid Y := (isAffinoid_iff _).mpr ⟨C, _, _, _, _, S, Q, hQ, ⟨φ⟩⟩
  refine ⟨Fact.out, isAdic_of_isAffinoid h' hY, fun y ↦ ⟨⊤, ?_, Opens.mem_top y⟩⟩
  exact (mem_propOpens_iff _).mpr ⟨C, _, _, _, _, _, _, _, hC, S, hS, Q, hQ,
    ⟨Y.restrictTopIso ≪≫ φ⟩⟩

end Single

theorem ReturnChart.necessary (ha : r.approx T) (hY : IsPerfectoidSpace p Y) : r.test p := by
  apply (path_iff r.aff r.σ r.finite p).mp
  exact powers_of_open p _ _ _ (Approximable.atlas _ _ _ _ _ ha)
    (Y.ofRestrict (T.above r.j).isOpenEmbedding) hY

variable {I : Type*} (R : I → ReturnChart F K)

/-- Criterion for the prescribed space itself. No density condition on
its perfectoid charts is needed in the forward direction. -/
theorem periodic_perfectoid_iff (hY : isSheafy Y)
    (hR : ∀ x : X, ∃ i, x ∈ Set.range (R i).j.base)
    (ha : ∀ i, (R i).approx T) :
    IsPerfectoidSpace p Y ↔ ∀ i, (R i).test p :=
  ⟨fun h i ↦ (R i).necessary p T (ha i) h, fun h ↦ (periodic T R p hY hR ha h).1⟩

/-- All inverse images of return charts are then affinoid perfectoid,
even when originally presented by a different perfectoid cover. -/
theorem ReturnChart.global_of_perfectoid (ha : r.approx T) (hY : IsPerfectoidSpace p Y) :
    IsPerfectoidAffinoid p (r.space T) ∧
    Dense (⋃ i, Set.range (scalars _ _ _ _ (r.cone T) i)) :=
  r.affinoid T p hY.2.1.isSheafy ha (r.necessary p T ha hY)

end ScottishTwentyFive.Eventual.Rigid
end
