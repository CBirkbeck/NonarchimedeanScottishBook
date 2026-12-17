module

public import LocalPerfectoid.Questions.Q05.Challenge
public import LocalPerfectoid.Questions.Q05.FiveMain

/-! # Problem 5: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

namespace ScottishBook.Question05

theorem solution : Statement := by
  exact LocalPerfectoid.ScottishBook.problem5

end ScottishBook.Question05
end

#check ScottishFive.complete_example
