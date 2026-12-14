module

public import LocalPerfectoid.Shared.FibreStableResultsDefinitions

/-!
# Problem 6: challenge

The shared witness for 6 and 21 rules out even a scalar-compatible retraction to the stably uniform nonperfectoid ring. The existence in 6 already follows from the known seminormality obstruction.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

universe u
open LocalPerfectoid.ScottishBook

namespace ScottishBook.Question06

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → StableFieldExample.{u} p

end ScottishBook.Question06
end
