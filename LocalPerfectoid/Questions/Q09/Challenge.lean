module

public import LocalPerfectoid.Shared.NineQuestion

/-!
# Problem 9: challenge

The general Huber-pair question has a negative answer. The example is non-Tate and nonanalytic; the Tate variant is not settled here.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section



namespace ScottishBook.Question09

def Statement : Prop :=
  ¬ ScottishBookQuestions.Question9.{0}

end ScottishBook.Question09
end
