module

public import LocalPerfectoid.Questions.Q23.Challenge
public import LocalPerfectoid.Shared.TameStatements

/-! # Problem 23: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

open ScottishBookQuestions

namespace ScottishBook.Question23

theorem solution : Statement := by
  intro p _
  obtain ⟨hex, h⟩ := LocalPerfectoid.ScottishBook.answers23_36 p
  exact ⟨hex, fun E hE ↦ (h E hE).1⟩

end ScottishBook.Question23
end

#check LocalPerfectoid.ScottishBook.problem23
