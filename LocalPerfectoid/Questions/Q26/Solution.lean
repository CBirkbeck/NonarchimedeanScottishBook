module

public import LocalPerfectoid.Questions.Q26.Challenge
public import LocalPerfectoid.Questions.Q26.TwentySixMain

/-! # Problem 26: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

namespace ScottishBook.Question26

theorem solution : Statement := by
  exact ScottishBookQuestions.question26

end ScottishBook.Question26
end

#check ScottishTwentySix.exists_quasicoherent
