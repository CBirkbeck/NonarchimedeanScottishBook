module
public import LocalPerfectoid.Questions.Q25.LateCompact
public import LocalPerfectoid.Questions.Q25.StrongDensity

/-! # Finite dynamics over arbitrary locally noetherian analytic adic spaces -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}

/-- Test the trace condition on the sections of all full inverse images
of the open. It is independent of the choice of affinoid presentations. -/
def TraceWindow (F : X ⟶ X) (p : ℕ) (V : Opens X) : Prop :=
  AffinePreimages F V ∧
    ∀ (a : ℕ → AffineOpen X)
      (ha : ∀ i, Set.range (a i).j.base = {x | (F.base)^[i] x ∈ V}),
      lateTrace F V a ha p

theorem late_iff_trace_window [Fact p.Prime] (V : Opens X) :
    LateWindow F p V ↔ TraceWindow F p V := by
  constructor
  · intro h
    exact ⟨h.affine, fun a ha ↦ (latePower_iff_trace F V a ha p).mp
      ((chart_iff_latePower F V a ha p 0).mp (h.chart p 0))⟩
  rintro ⟨hV, h⟩
  obtain ⟨a, ha⟩ := (affine_preimages_iff F V).mp hV
  exact ⟨a, ha, (latePower_iff_trace F V a ha p).mpr (h a ha)⟩

variable {Z : AdicSpace.{0}} (f : Z ⟶ Z) (hx : Z.IsLocallyNoetherianAnalytic)
    (hf : AdicSpace.IsFinite f) (p : ℕ) [Fact p.Prime]

include hx hf

/-- No field of definition, flatness or surjectivity assumption on the dynamics. -/
theorem problem25_intrinsic :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔ LateTest f.hom p :=
  (perfect_sw_iff f hx hf p).trans (late_iff p Z.property.isSheafy (finite_towerCover f hx hf))

theorem problem25_intrinsic_compact [CompactSpace Z.obj] :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔ FiniteLateCover f.hom p :=
  (perfect_sw_iff f hx hf p).trans
    (finite_late_iff f.hom p Z.property.isSheafy (finite_towerCover f hx hf))

theorem problem25_trace :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔
      ∀ z : Paths f.hom.base, ∃ (n : ℕ) (V : Opens Z.obj),
        z.val n ∈ V ∧ TraceWindow f.hom p V := by
  simp only [problem25_intrinsic f hx hf p, LateTest, late_iff_trace_window]

theorem problem25_trace_compact [CompactSpace Z.obj] :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔
      ∃ s : Finset (Opens Z.obj), (∀ V ∈ s, TraceWindow f.hom p V) ∧
        ∀ x : Z.obj, ∃ V ∈ s, x ∈ V := by
  simp only [problem25_intrinsic_compact f hx hf p, FiniteLateCover, late_iff_trace_window]

theorem problem25_intrinsic_universal :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y ∧
      ∀ (W : PreAdicSpace.{0}), IsPerfectoidSpace p W → ∀ L : ℕ → (W ⟶ Z.obj),
        (∀ n, L (n + 1) ≫ f.hom = L n) → ∃! k : W ⟶ Y, ∀ n, k ≫ T.level n = L n) ↔
      LateTest f.hom p := by
  refine Iff.trans ?_ ((universal_uniform_iff p f hx.isAnalytic).trans
    ((analytic_uniform_iff p f hx.isAnalytic).symm.trans
      (late_iff p Z.property.isSheafy (finite_towerCover f hx hf))))
  constructor
  · rintro ⟨Y, T, ht, hY, hu⟩
    exact ⟨Y, T, ((sw_iff_colimit T).mp ht).tilde, hY, hu⟩
  · rintro ⟨Y, T, ht, hY, hu⟩
    exact ⟨Y, T, (sw_tilde_iff p T Z.property.isSheafy (finite_towerCover f hx hf) hY).mpr ht, hY,
      hu⟩

theorem problem25_intrinsic_model {Y : PreAdicSpace.{0}} (T : PathCone f.hom Y)
    (hY : isSheafy Y) (ht : ScholzeWeinsteinCover T) (hu : StableOpens Y) :
    IsPerfectoidSpace p Y ↔ LateTest f.hom p :=
  (StableOpens.perfect_iff_exists T p Z.property.isSheafy (finite_towerCover f hx hf).affine hY
    ((sw_iff_colimit T).mp ht).tilde hu).trans
      (late_iff p Z.property.isSheafy (finite_towerCover f hx hf))

omit hx hf in
theorem stableOpens_of_perfect {Y : PreAdicSpace.{0}} (hY : IsPerfectoidSpace p Y) :
    StableOpens Y := by
  intro y
  obtain ⟨B, _, _, _, _, _, _, _, _, S, _, Q, hQ, w, hw, hy⟩ := perfect_chart_at p hY y
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, LocalPerfectoid.ScottishBook.Step.stable p B, S, Q, hQ, w, hw, hy⟩

/-- For a given tilde-limit the two additional conditions concern the model
itself. No extra conditions on the model are needed for the existence test. -/
theorem problem25_prescribed {Y : PreAdicSpace.{0}} (T : PathCone f.hom Y)
    (ht : ScholzeWeinsteinCover T) :
    IsPerfectoidSpace p Y ↔ isSheafy Y ∧ StableOpens Y ∧ LateTest f.hom p := by
  constructor
  · intro h
    exact ⟨h.2.1.isSheafy, stableOpens_of_perfect p h,
      (problem25_intrinsic f hx hf p).mp ⟨Y, T, ht, h⟩⟩
  rintro ⟨hY, hu, h⟩
  exact (problem25_intrinsic_model f hx hf p T hY ht hu).mpr h

/-- The same choice of limit represents compatible maps even from sheafy
spaces with a basis of complete uniform affinoids. -/
theorem problem25_uniform_sources :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y ∧
      ∀ (W : PreAdicSpace.{0}), isSheafy W → UniformOpens W → ∀ L : ℕ → (W ⟶ Z.obj),
        (∀ n, L (n + 1) ≫ f.hom = L n) → ∃! k : W ⟶ Y, ∀ n, k ≫ T.level n = L n) ↔
      LateTest f.hom p := by
  rw [← problem25_intrinsic f hx hf p]
  constructor
  · rintro ⟨Y, T, ht, hY, _⟩
    exact ⟨Y, T, ht, hY⟩
  rintro ⟨Y, T, ht, hY⟩
  have hb := UniformBasis.of_perfect T p Z.property.isSheafy hY ((sw_iff_colimit T).mp ht).tilde
  exact ⟨Y, T, ht, hY, fun _ hw hu ↦ UniformBasis.universal T Z.property.isSheafy
    (finite_towerCover f hx hf).affine hb hw hu⟩

end ScottishTwentyFive.Eventual.Rigid
end
