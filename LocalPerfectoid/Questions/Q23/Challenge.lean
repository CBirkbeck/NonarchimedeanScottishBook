module

public import LocalPerfectoid.Shared.FieldQuestions

/-!
# Problem 23: challenge

The completed tame field is specified independently using ramification indices. For every prime, the universal implication in Problem 23 is false, even for an isometric automorphism.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open ScottishBookQuestions

namespace ScottishBook.Question23

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (∃! E, IsCompletedTame p E) ∧
    ∀ E, IsCompletedTame p E → ¬ Question23 p E

end ScottishBook.Question23
end
