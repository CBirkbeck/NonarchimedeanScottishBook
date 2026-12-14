import LocalPerfectoid.Questions.Q02.BinomialCarry
import LocalPerfectoid.Questions.Q02.SignedCriterion
import LocalPerfectoid.Questions.Q02.LaurentRecovery
import LocalPerfectoid.Questions.Q02.TiltedDifference
import LocalPerfectoid.Questions.Q02.Challenge
import LocalPerfectoid.Shared.Solution
import LocalPerfectoid.Shared.ScottishBook
import LocalPerfectoid.Shared.StableDescent
import LocalPerfectoid.Shared.MixedResults
import LocalPerfectoid.Questions.Q02.MixedGluing
import LocalPerfectoid.Shared.MixedSpace
import LocalPerfectoid.Questions.Q02.LocalUniformity
import LocalPerfectoid.Questions.Q02.CechCriterion

noncomputable section



namespace ScottishBook.Question02

/-- The construction satisfies the fully expanded claim in `Challenge.lean`. -/
theorem solution : Statement := by
  exact LocalPerfectoid.solution

end ScottishBook.Question02
end

#check LocalPerfectoid.ScottishBook.problem2_mixed
#check LocalPerfectoid.ScottishBook.problem2_mixed_obstruction
#check LocalPerfectoid.ScottishBook.problem2_sheafy
#check LocalPerfectoid.ScottishBook.problem2_stably_uniform
#check LocalPerfectoid.ScottishBook.sheafy_iff_stably_uniform_of_perfectoid_rational_cover
#check ScottishBook.Question02.CechCriterion.perfectoid_of_small_cech_lifting
