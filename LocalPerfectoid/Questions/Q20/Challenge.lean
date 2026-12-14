module

public import LocalPerfectoid.Questions.Q20.TwentyQuestion

/-!
# Problem 20: challenge

The uniform completion statement is proved for perfectoid Tate bases in characteristic p. The mixed-characteristic argument remains a mathematical proposal; the collision lemma is only one step.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section



namespace ScottishBook.Question20

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ScottishBookQuestions.Question20CharP p

end ScottishBook.Question20
end
