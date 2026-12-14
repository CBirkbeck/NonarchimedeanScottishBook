module

public import LocalPerfectoid.Shared.FieldQuestions

/-!
# Problem 36: challenge

Tame algebraicity is sufficient but unnecessary for continuous maps. Without continuity it is insufficient even for a map fixing the parameter; no parameter-image-only characterization can work.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open ScottishBookQuestions

namespace ScottishBook.Question36

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (∃! E, IsCompletedTame p E) ∧
    ∀ E, IsCompletedTame p E →
      ¬ Necessary36 p E ∧ ContinuousSufficiency36 p E ∧ ¬ AbstractSufficiency36 p E

end ScottishBook.Question36
end
