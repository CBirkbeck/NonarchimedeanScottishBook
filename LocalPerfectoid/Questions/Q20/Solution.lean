module

public import LocalPerfectoid.Questions.Q20.FixedApproximation
public import LocalPerfectoid.Questions.Q20.KummerTrace
public import LocalPerfectoid.Questions.Q20.FourierApprox
public import LocalPerfectoid.Questions.Q20.TwentyDescentCover
public import LocalPerfectoid.Questions.Q20.TwentyImproved
public import LocalPerfectoid.Questions.Q20.TwentyImprovedQuotients
public import LocalPerfectoid.Questions.Q20.Challenge
public import LocalPerfectoid.Questions.Q20.TwentyMain
public import LocalPerfectoid.Questions.Q20.TwentyCollision

@[expose] public section
noncomputable section



namespace ScottishBook.Question20

theorem solution : Statement := by
  exact LocalPerfectoid.ScottishBook.problem20_charP

end ScottishBook.Question20
end
