import LocalPerfectoid.Questions.Q06.Challenge
import LocalPerfectoid.Shared.FibreStableResults

/-! # Problem 6: proofs of the statements in `Challenge.lean` -/

noncomputable section

universe u
open LocalPerfectoid.ScottishBook

namespace ScottishBook.Question06

theorem solution : Statement.{u} := by
  exact LocalPerfectoid.ScottishBook.problem6_and_21

end ScottishBook.Question06
end
