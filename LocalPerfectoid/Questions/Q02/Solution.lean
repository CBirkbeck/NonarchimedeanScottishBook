import LocalPerfectoid.Questions.Q02.Challenge
import LocalPerfectoid.Shared.Solution
import LocalPerfectoid.Shared.ScottishBook
import LocalPerfectoid.Shared.StableDescent
import LocalPerfectoid.Shared.MixedResults
import LocalPerfectoid.Questions.Q02.MixedGluing
import LocalPerfectoid.Shared.MixedSpace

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
