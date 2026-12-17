module
public import LocalPerfectoid.Questions.Q16.OrbitAtlas
public import LocalPerfectoid.Questions.Q16.ProAtlas

/-! # A sheaf quotient criterion on both perfectoid sites -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open CategoryTheory Opposite Site TauCeti

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ι : Type} {A : ι → Aff p}

/-- The two projections of a local orbit relation must come from a
perfectoid space and be pro-étale. Everything here is expressed before
taking a quotient. -/
def OrbitRelation {J : GrothendieckTopology (Aff p)} {X : Sheaf J (Type 1)}
    {ρ : G →* End X} {U V : Aff p} (c : Orbit.Chart ρ U) (d : Orbit.Chart ρ V) : Prop :=
  ∃ (R : AdicSpace.{0}) (s : R ⟶ U.space) (t : R ⟶ V.space),
    ProEtale (B := U) s ∧ ProEtale (B := V) t ∧
    (∀ (Z : Aff p) (g : Z.space ⟶ R),
      c.Match d (Z := Z) (show Z.space ⟶ U.space from g ≫ s)
        (show Z.space ⟶ V.space from g ≫ t)) ∧
    ∀ (Z : Aff p) (a : Z ⟶ U) (b : Z ⟶ V), c.Match d a b →
      ∃! g : Z.space ⟶ R, g ≫ s = (Perf.forget p).map a ∧ g ≫ t = (Perf.forget p).map b

/-- The test uses only local sections of the original sheaf and the orbit
relations on affinoid perfectoid tests. -/
def OrbitTest {J : GrothendieckTopology (Aff p)} {X : Sheaf J (Type 1)}
    (ρ : G →* End X) : Prop :=
  ∃ (ι : Type) (A : ι → Aff p) (s : ∀ i, Orbit.Chart ρ (A i)),
    Orbit.Covers s ∧ ∀ i j, OrbitRelation (s i) (s j)

section
variable {X : Sheaf (proTopology p) (Type 1)}

theorem Etale.lifts (v : ∀ i, pRep p (A i) ⟶ X)
    [EffectiveEpiFamily (fun i ↦ pRep p (A i)) v] : Orbit.Lifts A v := by
  intro U a
  have := Etale.locally_surjective v
  refine ⟨_, Presheaf.imageSieve_mem _ (Etale.atlasMap v) (value a), ?_⟩
  rintro V f ⟨⟨i, ⟨u⟩⟩, hu⟩
  refine ⟨i, u, value.injective ?_⟩
  rw [value_comp]
  exact hu.symm

theorem Etale.relation_iff {ρ : G →* End X} {U V : Aff p}
    (c : Orbit.Chart ρ U) (d : Orbit.Chart ρ V) :
    OrbitRelation c d ↔ Etale.Kernel c.arrow d.arrow := by
  simp only [OrbitRelation, Etale.Kernel, Orbit.Chart.match_iff, pMap]

/-- Exact test for the pro-étale sheaf quotient of an arbitrary action. -/
theorem Etale.orbit_iff (ρ : G →* End X) : Etale.Diamond (Orbit.space ρ) ↔ OrbitTest ρ := by
  constructor
  · rintro ⟨I, T, v, hv, h⟩
    choose s hs using fun i ↦ Orbit.Chart.exists_chart (v i)
    refine ⟨I, T, s, (Orbit.covers_iff s).mpr ?_, fun i j ↦ (Etale.relation_iff _ _).mpr ?_⟩
    · simp_rw [hs]; exact Etale.lifts v
    · rw [hs, hs]; exact h i j
  · rintro ⟨I, T, s, hc, h⟩
    exact ⟨I, T, _, hc.effective, fun i j ↦ (Etale.relation_iff _ _).mp (h i j)⟩
end

section
variable {X : Sheaf (vTopology p) (Type 1)}

theorem covers_iff_lifts (v : ∀ i, vRep p (A i) ⟶ X) : Covers A v ↔ Orbit.Lifts A v := by
  constructor
  · intro h U a
    obtain ⟨I, hI, T, q, hq, hc⟩ := h U a
    refine ⟨Sieve.ofArrows _ q, (cover_iff _ _).mpr
      ⟨I, hI, T, q, fun i ↦ ⟨_, 𝟙 _, q i, Presieve.ofArrows.mk i, Category.id_comp _⟩, hc⟩, ?_⟩
    rintro V f ⟨W, k, u, hu, rfl⟩
    obtain ⟨i⟩ := hu
    obtain ⟨j, t, ht⟩ := hq i
    refine ⟨j, k ≫ t, ?_⟩
    unfold vMap at ht
    rw [← section_comp_assoc, ht, section_comp_assoc]
  · intro h U a
    obtain ⟨S, hS, H⟩ := h U a
    obtain ⟨I, hI, T, q, hq, hc⟩ := (cover_iff _ _).mp hS
    exact ⟨I, hI, T, q, fun i ↦ H _ _ (hq i), hc⟩

theorem orbit_relation_iff {ρ : G →* End X} {U V : Aff p}
    (c : Orbit.Chart ρ U) (d : Orbit.Chart ρ V) :
    OrbitRelation c d ↔ DiamondRelation c.arrow d.arrow := by
  simp only [OrbitRelation, DiamondRelation, Orbit.Chart.match_iff, vMap]

/-- Exact test for the v-sheaf quotient of an arbitrary action. -/
theorem orbit_iff (ρ : G →* End X) : Diamond (Orbit.space ρ) ↔ OrbitTest ρ := by
  constructor
  · rintro ⟨I, T, v, hv, h⟩
    choose s hs using fun i ↦ Orbit.Chart.exists_chart (v i)
    refine ⟨I, T, s, (Orbit.covers_iff s).mpr ?_, fun i j ↦ (orbit_relation_iff _ _).mpr ?_⟩
    · simp_rw [hs]; exact (covers_iff_lifts v).mp hv
    · rw [hs, hs]; exact h i j
  · rintro ⟨I, T, s, hc, h⟩
    exact ⟨I, T, _, (covers_iff_lifts _).mpr ((Orbit.covers_iff s).mp hc),
      fun i j ↦ (orbit_relation_iff _ _).mp (h i j)⟩
end

end ScottishSixteen.Support.Perf
end
