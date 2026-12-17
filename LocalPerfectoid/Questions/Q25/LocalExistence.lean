module
public import LocalPerfectoid.Questions.Q25.PathUniversal
public import LocalPerfectoid.Questions.Q25.UniformPaths

/-! # Uniform chart criterion for existence and universality -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Perfectoid CategoryTheory PreAdicSpace ScottishBook.Question26 Model Local

variable (p : ℕ) [Fact p.Prime] {X : AdicSpace.{0}} (f : X ⟶ X)

/-- Each chart is chosen independently. Only the finite-stage section test
is used to promote its uniform ring to a perfectoid one. -/
theorem analytic_uniform_iff (ha : X.IsAnalytic) :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y), TildeCover T ∧ IsPerfectoidSpace p Y) ↔
      UniformLocalPaths f.hom p :=
  (analytic_tilde_iff p f ha).trans (uniform_local_paths_iff f.hom p).symm

theorem universal_uniform_iff (ha : X.IsAnalytic) :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y), TildeCover T ∧ IsPerfectoidSpace p Y ∧
      ∀ (Z : PreAdicSpace.{0}), IsPerfectoidSpace p Z → ∀ L : ℕ → (Z ⟶ X.obj),
        (∀ n, L (n + 1) ≫ f.hom = L n) → ∃! g : Z ⟶ Y, ∀ n, g ≫ T.level n = L n) ↔
      UniformLocalPaths f.hom p := by
  rw [← analytic_uniform_iff p f ha]
  constructor
  · rintro ⟨Y, T, ht, hy, _⟩
    exact ⟨Y, T, ht, hy⟩
  rintro ⟨Y, T, ht, hy⟩
  exact ⟨Y, T, ht, hy, fun _ hz ↦ perfect_tilde_universal p T X.property.isSheafy
    (affine_charts_iff.mpr ha) ht hy hz⟩

end ScottishTwentyFive.Eventual.Rigid
end
