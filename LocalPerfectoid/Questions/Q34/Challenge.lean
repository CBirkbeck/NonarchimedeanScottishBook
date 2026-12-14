module

public import LocalPerfectoid.Shared.AdicFibreResultsDefinitions

/-!
# Problem 34: challenge

Fibres are categorical adic pullbacks over the completed residue pair, retaining its higher-rank valuation data. Under this convention the example contradicts the book’s affinoid comment. The morphism is not finite.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open LocalPerfectoid.Fibres

namespace ScottishBook.Question34

def Statement : Prop :=
  ∀ (p : ℕ) (h : p.Prime) (hne : p ≠ 2),
    letI : Fact p.Prime := ⟨h⟩
    FibreCounterexample p

end ScottishBook.Question34
end
