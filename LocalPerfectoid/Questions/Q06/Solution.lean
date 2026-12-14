module

public import LocalPerfectoid.Questions.Q06.Challenge
public import LocalPerfectoid.Shared.FibreStableResults

@[expose] public section
noncomputable section

universe u
open LocalPerfectoid.ScottishBook

namespace ScottishBook.Question06

theorem solution : Statement.{u} := by
  exact LocalPerfectoid.ScottishBook.problem6_and_21

end ScottishBook.Question06
end
