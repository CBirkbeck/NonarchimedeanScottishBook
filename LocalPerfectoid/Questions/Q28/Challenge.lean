module

public import LocalPerfectoid.Shared.Problem28Definitions

/-!
# Problem 28: challenge

For every prime there is a perfectoid Tate domain and a strict multiplier with closed image which vanishes on a nonempty rational open. The target also records nonflatness. Mixed-characteristic examples are imported by Solution.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open LocalPerfectoid.ScottishBook

namespace ScottishBook.Question28

def Statement : Prop :=
  ∀ p : ℕ, p.Prime → StrictVanishing p

end ScottishBook.Question28
end
