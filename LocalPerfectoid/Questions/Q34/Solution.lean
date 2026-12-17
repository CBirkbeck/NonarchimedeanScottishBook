module

public import LocalPerfectoid.Questions.Q34.Challenge
public import LocalPerfectoid.Shared.AdicFibreResults
public import LocalPerfectoid.Questions.Q34.FiniteAdicFibres
public import LocalPerfectoid.Shared.Translation
public import LocalPerfectoid.Questions.Q34.ReducedFibres
public import LocalPerfectoid.Shared.Fibres
public import LocalPerfectoid.Shared.Obstruction
public import LocalPerfectoid.Questions.Q34.Tower

/-! # Problem 34: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

open LocalPerfectoid.Fibres

namespace ScottishBook.Question34

theorem solution : Statement := by
  exact LocalPerfectoid.Fibres.problem34

end ScottishBook.Question34
end

#check LocalPerfectoid.ScottishBook.problem34_finite
