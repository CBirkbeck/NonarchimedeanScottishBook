module

public import LocalPerfectoid.Shared.Problem

/-!
# Problem 2: challenge

This independent target is the uniform equal-characteristic rational-cover statement. The solution also imports the mixed-characteristic and geometric variants. The presentation is nonsheafy; the sheafification interpretation is in SCOPE.md.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section



namespace ScottishBook.Question02

def Statement : Prop :=
  ∀ p : ℕ, p.Prime → LocalPerfectoid.Statement p

end ScottishBook.Question02
end
