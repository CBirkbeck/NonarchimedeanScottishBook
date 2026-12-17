module

public import LocalPerfectoid.Questions.Q35.Challenge
public import LocalPerfectoid.Questions.Q35.Problem35
public import LocalPerfectoid.Questions.Q35.ConcreteObstruction

/-! # Problem 35: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

universe u
open LocalPerfectoid.ScottishBook

namespace ScottishBook.Question35

theorem solution : Statement.{u} := by
  exact LocalPerfectoid.ScottishBook.problem35

end ScottishBook.Question35
end
