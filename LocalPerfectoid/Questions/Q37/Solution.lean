module
public import LocalPerfectoid.Questions.Q37.RestrictedRank
public import LocalPerfectoid.Questions.Q37.GenericDerivative
public import LocalPerfectoid.Questions.Q37.NonreducedCut
public import LocalPerfectoid.Questions.Q37.FiniteFrobenius
public import LocalPerfectoid.Questions.Q37.Horizontal

public import LocalPerfectoid.Questions.Q37.Challenge
public import LocalPerfectoid.Questions.Q37.ThirtySeven

/-! # Problem 37: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

namespace ScottishBook.Question37

theorem solution : Statement := by
  exact LocalPerfectoid.ScottishBook.answer37

end ScottishBook.Question37
end

#check LocalPerfectoid.ScottishBook.problem37
