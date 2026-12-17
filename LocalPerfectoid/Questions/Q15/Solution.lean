module
public import LocalPerfectoid.Questions.Q15.Challenge
public import LocalPerfectoid.Questions.Q15.Examples

/-! # Coherence of Witt vectors over a valuation ring -/

@[expose] public section
namespace ScottishBook.Question15

theorem solution : Statement :=
  fun p _ V _ _ _ _ K _ _ _ _ _ ↦ LocalPerfectoid.ScottishBook.problem15 p V K

theorem classification : Classification :=
  fun p _ V _ _ _ _ _ ↦ LocalPerfectoid.ScottishBook.problem15_classification p V

theorem examples : Examples :=
  fun p _ ↦ ⟨LocalPerfectoid.ScottishBook.problem15_negative p,
    LocalPerfectoid.ScottishBook.problem15_incomplete p⟩

end ScottishBook.Question15
