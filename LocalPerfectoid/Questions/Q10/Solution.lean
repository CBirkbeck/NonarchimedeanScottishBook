module

public import LocalPerfectoid.Questions.Q10.Challenge
public import LocalPerfectoid.Questions.Q10.OtherProblem10

/-! # Problem 10: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

open TauCeti.Huber TauCeti.ValuationSpectrum

namespace ScottishBook.Question10

theorem solution : Statement := by
  exact LocalPerfectoid.NonTate.problem10_pair

end ScottishBook.Question10
end
