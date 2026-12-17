module

public import LocalPerfectoid.Questions.Q24.Challenge
public import LocalPerfectoid.Shared.Problem28
public import LocalPerfectoid.Shared.MixedSpace

/-! # Problem 24: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

open LocalPerfectoid.ScottishBook

namespace ScottishBook.Question24

theorem solution : Statement := by
  exact LocalPerfectoid.ScottishBook.problem28

end ScottishBook.Question24
end
