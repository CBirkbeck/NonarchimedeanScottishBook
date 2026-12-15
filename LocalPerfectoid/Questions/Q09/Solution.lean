module

public import LocalPerfectoid.Questions.Q09.PerfectRetract
public import LocalPerfectoid.Questions.Q09.BranchFamily
public import LocalPerfectoid.Questions.Q09.BranchQuotient

public import LocalPerfectoid.Questions.Q09.Challenge
public import LocalPerfectoid.Questions.Q09.NineMain
public import LocalPerfectoid.Questions.Q09.Descent
public import LocalPerfectoid.Questions.Q09.SplittingCover

@[expose] public section
noncomputable section



namespace ScottishBook.Question09

theorem solution : Statement := by
  exact LocalPerfectoid.ScottishBook.problem9

end ScottishBook.Question09
end

#check LocalPerfectoid.ScottishBook.problem9_complete
