module

public import LocalPerfectoid.Questions.Q01.Challenge
public import LocalPerfectoid.Questions.Q01.UniformStatements
public import LocalPerfectoid.Questions.Q01.UniformHuber

/-! # Problem 1: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

universe u

namespace ScottishBook.Question01

theorem solution : Statement.{u} := by
  exact LocalPerfectoid.ScottishBook.answer1

end ScottishBook.Question01
end

#check LocalPerfectoid.ScottishBook.problem1_huber
