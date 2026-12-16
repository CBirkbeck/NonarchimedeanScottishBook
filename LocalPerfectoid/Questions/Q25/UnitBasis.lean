module

public import LocalPerfectoid.Questions.Q25.GaussUnit

/-! # Orthonormal families in finite extensions of complete ultrametric fields -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function Module Finset

/-- An orthonormal basis of the given finite extension for its multiplicative norm. -/
def UnitBasis (F L : Type) [NontriviallyNormedField F] [NontriviallyNormedField L]
    [NormedAlgebra F L] : Prop :=
  ∃ e : Fin (Module.finrank F L) → L, (∀ i, ‖e i‖ = 1) ∧
    ∀ a : Fin (Module.finrank F L) → F, ∀ i, ‖a i‖ ≤ ‖∑ j, a j • e j‖

end ScottishTwentyFive.Eventual.Stable
end
