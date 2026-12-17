module

public import LocalPerfectoid.Questions.Q28.Challenge
public import LocalPerfectoid.Shared.Problem28
public import LocalPerfectoid.Shared.MixedSpace

/-! # Problem 28: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

open LocalPerfectoid.ScottishBook

namespace ScottishBook.Question28

theorem solution : Statement := by
  exact LocalPerfectoid.ScottishBook.problem28

end ScottishBook.Question28
end

#check LocalPerfectoid.ScottishBook.problem28_stable_Cp
