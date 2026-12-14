module

public import LocalPerfectoid.Questions.Q02.Challenge
public import LocalPerfectoid.Shared.Solution
public import LocalPerfectoid.Shared.ScottishBook
public import LocalPerfectoid.Shared.StableDescent
public import LocalPerfectoid.Shared.MixedResults
public import LocalPerfectoid.Questions.Q02.MixedGluing
public import LocalPerfectoid.Shared.MixedSpace

@[expose] public section
noncomputable section



namespace ScottishBook.Question02

theorem solution : Statement := by
  exact LocalPerfectoid.solution

end ScottishBook.Question02
end

#check LocalPerfectoid.ScottishBook.problem2_mixed
#check LocalPerfectoid.ScottishBook.problem2_mixed_obstruction
#check LocalPerfectoid.ScottishBook.problem2_sheafy
#check LocalPerfectoid.ScottishBook.problem2_stably_uniform
