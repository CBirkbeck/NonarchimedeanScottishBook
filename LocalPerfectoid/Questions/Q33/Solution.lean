module
public import LocalPerfectoid.Questions.Q33.Challenge
public import LocalPerfectoid.Questions.Q33.Descent
public import LocalPerfectoid.Questions.Q33.Complete

/-! # Filtered descent and adic completeness for Problem 33 -/

@[expose] public section
namespace ScottishBook.Question33

theorem solution : Statement :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hc he hp ht hQ h1 hl hP hr ↦
    ScottishThirtyThree.sheafy_of_filtered_retraction ha hc he hp ht hQ h1 hl hP hr

theorem completeness : Completeness :=
  fun p _ _ _ _ _ _ _ _ _ _ _ P _ ha ↦ ScottishThirtyThree.witt_topology p P ha

end ScottishBook.Question33
