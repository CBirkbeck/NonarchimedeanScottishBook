import LocalPerfectoid.Questions.Q21.TwentyOneMain
import LocalPerfectoid.Questions.Q21.AdicLimit
import LocalPerfectoid.Questions.Q21.TwentyOneReduction
import LocalPerfectoid.Questions.Q21.Challenge
import LocalPerfectoid.Questions.Q21.ResidueCriterion
import LocalPerfectoid.Shared.FibreStableResults

/-! # Problem 21: proofs of the statements in `Challenge.lean` -/

noncomputable section

universe u
open LocalPerfectoid.ScottishBook TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBook.Question21

theorem counterexample : Counterexample.{u} := by
  exact LocalPerfectoid.ScottishBook.problem6_and_21

theorem rootCriterion : RootCriterion := by
  exact @LocalPerfectoid.ScottishBook.problem21_ring

theorem tower : TowerStatement := sheafy_tower_all

end ScottishBook.Question21
end

#check LocalPerfectoid.ScottishBook.problem21_space
#check LocalPerfectoid.ScottishBook.problem21_powers
