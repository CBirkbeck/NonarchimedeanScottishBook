module

public import LocalPerfectoid.Questions.Q05.FiveQuestion

/-!
# Problem 5: challenge

At every prime, the Witt-vector tensor construction in the original question can fail stable uniformity.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section



namespace ScottishBook.Question05

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ¬ ScottishBookQuestions.Question5 p

end ScottishBook.Question05
end
