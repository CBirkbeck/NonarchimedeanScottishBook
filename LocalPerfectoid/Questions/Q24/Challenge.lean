module

public import LocalPerfectoid.Shared.Problem28Definitions

/-!
# Problem 24: challenge

The shared target with Problem 28 includes an explicitly nonzero, nonflat completed rational localization of a perfectoid Tate domain. This is stronger than the previously known general negative answer to 24.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open LocalPerfectoid.ScottishBook

namespace ScottishBook.Question24

def Statement : Prop :=
  ∀ p : ℕ, p.Prime → StrictVanishing p

end ScottishBook.Question24
end
