module

public import LocalPerfectoid.Questions.Q36.Challenge
public import LocalPerfectoid.Shared.TameStatements
public import LocalPerfectoid.Questions.Q36.Density
public import LocalPerfectoid.Questions.Q36.Proper
public import LocalPerfectoid.Questions.Q36.Distance

/-! # Problem 36: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

open ScottishBookQuestions

namespace ScottishBook.Question36

theorem solution : Statement := by
  intro p _
  obtain ⟨hex, h⟩ := LocalPerfectoid.ScottishBook.answers23_36 p
  exact ⟨hex, fun E hE ↦ (h E hE).2⟩

end ScottishBook.Question36
end

#check LocalPerfectoid.ScottishBook.problem36_criterion
#check LocalPerfectoid.ScottishBook.problem36_abstract_criterion
#check LocalPerfectoid.ScottishBook.problem36_no_parameter_criterion
