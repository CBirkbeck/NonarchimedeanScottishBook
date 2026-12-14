module

public import LocalPerfectoid.Questions.Q04.Challenge
public import LocalPerfectoid.Questions.Q04.FibreStableOpen

@[expose] public section
noncomputable section

open LocalPerfectoid.ScottishBook

namespace ScottishBook.Question04

theorem solution : Statement := by
  exact LocalPerfectoid.ScottishBook.problem4

end ScottishBook.Question04
end
