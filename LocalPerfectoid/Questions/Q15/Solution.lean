module
public import LocalPerfectoid.Questions.Q15.Challenge
public import LocalPerfectoid.Questions.Q15.Classification

/-! # Coherence of Witt vectors over a valuation ring -/

@[expose] public section
namespace ScottishBook.Question15

theorem solution : Statement :=
  fun p _ V _ _ _ _ K _ _ _ _ _ ↦ LocalPerfectoid.ScottishBook.problem15 p V K

theorem classification : Classification :=
  fun p _ V _ _ _ _ _ ↦ LocalPerfectoid.ScottishBook.problem15_classification p V

end ScottishBook.Question15
