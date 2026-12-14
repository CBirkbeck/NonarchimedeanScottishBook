module

public import LocalPerfectoid.Questions.Q03.Challenge
public import LocalPerfectoid.Questions.Q03.InvariantFixed

@[expose] public section
noncomputable section

universe u v
open TauCeti TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBook.Question03

theorem solution : Statement.{u,v} := by
  exact @LocalPerfectoid.ScottishBook.problem3

end ScottishBook.Question03
end
