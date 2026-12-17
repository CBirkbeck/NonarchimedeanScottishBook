module
public import LocalPerfectoid.Questions.Q16.OrbitCriterion
public import LocalPerfectoid.Questions.Q16.ResponseAtlas

/-! # Categorical quotients tested by compatible target sections -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf
open CategoryTheory Opposite Site TauCeti Orbit

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

/-- The equality relation of two responses, before any representability
or smallness assertion concerning the coherent families. -/
def ResponseRelation {J : GrothendieckTopology (Aff p)} {X : Sheaf J (Type 1)}
    {D : Sheaf J (Type 1) → Prop} {ρ : G →* End X} {U V : Aff p}
    (c : Response D ρ U) (d : Response D ρ V) : Prop :=
  ∃ (R : AdicSpace.{0}) (s : R ⟶ U.space) (t : R ⟶ V.space),
    ProEtale (B := U) s ∧ ProEtale (B := V) t ∧
    (∀ (Z : Aff p) (g : Z.space ⟶ R),
      c.res (V := Z) (show Z.space ⟶ U.space from g ≫ s) =
      d.res (V := Z) (show Z.space ⟶ V.space from g ≫ t)) ∧
    ∀ (Z : Aff p) (a : Z ⟶ U) (b : Z ⟶ V), c.res a = d.res b →
      ∃! g : Z.space ⟶ R, g ≫ s = (Perf.forget p).map a ∧ g ≫ t = (Perf.forget p).map b

/-- The categorical test asks for an atlas of coherent response families.
No universal arrow is part of the test. -/
def ResponseTest {J : GrothendieckTopology (Aff p)} {X : Sheaf J (Type 1)}
    (D : Sheaf J (Type 1) → Prop) (ρ : G →* End X) : Prop :=
  ∃ (ι : Type) (A : ι → Aff p) (s : ∀ i, Response D ρ (A i)),
    Response.Covers s ∧ ∀ i j, ResponseRelation (s i) (s j)

namespace Etale

variable {X Y : Sheaf (proTopology p) (Type 1)} {ρ : G →* End X}

theorem response_relation (r : Realization Diamond ρ Y) {U V : Aff p}
    (c : Response Diamond ρ U) (d : Response Diamond ρ V) :
    ResponseRelation c d ↔ Kernel (r.e U c) (r.e V d) := by
  simp only [ResponseRelation, Kernel, r.pair, pMap]

theorem response_atlas (r : Realization Diamond ρ Y) :
    Diamond Y ↔ ResponseTest Diamond ρ := by
  constructor
  · rintro ⟨I, A, v, hv, h⟩
    let s (i : I) := (r.e _).symm (v i)
    have hs (i : I) : r.e _ (s i) = v i := (r.e _).apply_symm_apply _
    refine ⟨I, A, s, (r.covers s).mpr ?_, fun i j ↦ (response_relation r _ _).mpr ?_⟩
    · simp_rw [hs]; exact lifts v
    · rw [hs, hs]; exact h i j
  · rintro ⟨I, A, s, hc, h⟩
    exact ⟨I, A, _, ((r.covers s).mp hc).effective, fun i j ↦ (response_relation r _ _).mp (h i j)⟩

/-- A categorical quotient exists in diamonds on the pro-étale site
exactly when the coherent response test succeeds. -/
theorem categorical_iff (ρ : G →* End X) :
    Orbit.HasQuotient Diamond ρ ↔ ResponseTest Diamond ρ := by
  constructor
  · rintro ⟨q, hq⟩
    exact (response_atlas (Realization.ofQuotient q hq)).mp q.mem
  · rintro ⟨I, A, s, hc, h⟩
    have : ∀ U, Small.{1} (Response Diamond ρ U) := hc.small
    exact Response.universal ((response_atlas (Realization.canonical Diamond ρ)).mpr
      ⟨I, A, s, hc, h⟩)

end Etale

variable {X Y : Sheaf (vTopology p) (Type 1)} {ρ : G →* End X}

theorem response_relation (r : Realization Diamond ρ Y) {U V : Aff p}
    (c : Response Diamond ρ U) (d : Response Diamond ρ V) :
    ResponseRelation c d ↔ DiamondRelation (r.e U c) (r.e V d) := by
  simp only [ResponseRelation, DiamondRelation, r.pair, vMap]

theorem response_atlas (r : Realization Diamond ρ Y) :
    Diamond Y ↔ ResponseTest Diamond ρ := by
  constructor
  · rintro ⟨I, A, v, hv, h⟩
    let s (i : I) := (r.e _).symm (v i)
    have hs (i : I) : r.e _ (s i) = v i := (r.e _).apply_symm_apply _
    refine ⟨I, A, s, (r.covers s).mpr ?_, fun i j ↦ (response_relation r _ _).mpr ?_⟩
    · simp_rw [hs]; exact (covers_iff_lifts v).mp hv
    · rw [hs, hs]; exact h i j
  · rintro ⟨I, A, s, hc, h⟩
    exact ⟨I, A, _, (covers_iff_lifts _).mpr ((r.covers s).mp hc),
      fun i j ↦ (response_relation r _ _).mp (h i j)⟩

/-- A categorical quotient exists in diamonds on the v-site
exactly when the coherent response test succeeds. -/
theorem categorical_iff (ρ : G →* End X) :
    Orbit.HasQuotient Diamond ρ ↔ ResponseTest Diamond ρ := by
  constructor
  · rintro ⟨q, hq⟩
    exact (response_atlas (Realization.ofQuotient q hq)).mp q.mem
  · rintro ⟨I, A, s, hc, h⟩
    have : ∀ U, Small.{1} (Response Diamond ρ U) := hc.small
    exact Response.universal ((response_atlas (Realization.canonical Diamond ρ)).mpr
      ⟨I, A, s, hc, h⟩)

end ScottishSixteen.Support.Perf
end
