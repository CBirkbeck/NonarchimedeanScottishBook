module

public import LocalPerfectoid.Questions.Q18.EighteenEtale
public import TauCeti.RingTheory.Huber.Normed

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

namespace ScottishEighteen
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter
noncomputable section
variable (p : ℕ) (A : ℕ → Type) [∀ i, CommRing (A i)]
    [∀ i, UniformSpace (A i)] [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)

/-- The trace condition uses only the original finite levels and their
transition maps. Its definition does not refer to any infinite level. -/
def TraceCriterion : Prop :=
  ∃ n, ∃ π : A n, IsPseudoUniformizer π ∧
    (∃ u ∈ powerBoundedSubring (A n), (p:A n) = π^(2*p+2)*u) ∧
    ∀ i, ∀ hi : n ≤ i, ∀ a ∈ powerBoundedSubring (A i),
      ∃ j, ∃ hj : i ≤ j,
        HasTrace p (powerBoundedSubring (A j)) (σ n j (hi.trans hj) π) (σ i j hj a)

end
end ScottishEighteen
end
