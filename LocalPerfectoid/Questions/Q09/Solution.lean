module

public import LocalPerfectoid.Questions.Q09.PerfectRetract
public import LocalPerfectoid.Questions.Q09.BranchFamily
public import LocalPerfectoid.Questions.Q09.Neighbourhood
public import LocalPerfectoid.Questions.Q09.TateAscent
public import LocalPerfectoid.Questions.Q09.AnalyticAscent

public import LocalPerfectoid.Questions.Q09.Challenge
public import LocalPerfectoid.Questions.Q09.NineMain
public import LocalPerfectoid.Questions.Q09.Descent
public import LocalPerfectoid.Questions.Q09.SplittingCover

/-! # Problem 9: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

namespace ScottishBook.Question09

theorem solution : Statement := by
  exact LocalPerfectoid.ScottishBook.problem9

theorem tate : TateStatement := by
  intro A B _ _ _ _ _ _ _ _ S T f hf P Q h
  exact ScottishNine.problem9_tate_ascent hf P Q h

theorem analytic : AnalyticStatement := by
  intro A B _ _ _ _ _ _ _ _ S T f hf ha P Q h
  exact ScottishNine.problem9_analytic_ascent hf ha P Q h

end ScottishBook.Question09
end

#check LocalPerfectoid.ScottishBook.problem9_complete
