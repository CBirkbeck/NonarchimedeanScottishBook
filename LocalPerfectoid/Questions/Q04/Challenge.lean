module

public import LocalPerfectoid.Questions.Q04.FibreStableOpenDefinitions

/-!
# Problem 4: challenge

For every odd prime, a stably uniform sheafy Tate domain has a proper dense principal perfectoid open but is itself nonperfectoid.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open LocalPerfectoid.ScottishBook

namespace ScottishBook.Question04

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → DensePerfectoidOpen p

end ScottishBook.Question04
end
