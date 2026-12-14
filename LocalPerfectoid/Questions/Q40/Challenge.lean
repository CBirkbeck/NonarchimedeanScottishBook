module

public import LocalPerfectoid.Questions.Q40.AdicTowerResultsDefinitions

/-!
# Problem 40: challenge

The constant identity tower has perfectoid tilde-limits on completed fibres but no perfectoid global tilde-limit. The motivating abelian-variety towers have additional hypotheses and remain separate.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open LocalPerfectoid.ScottishBook.Tower

namespace ScottishBook.Question40

def Statement : Prop :=
  ∀ (p : ℕ) (h : p.Prime) (hne : p ≠ 2),
    letI : Fact p.Prime := ⟨h⟩
    IdentityTowerCounterexample p

end ScottishBook.Question40
end
