module
public import LocalPerfectoid.Questions.Q33.Challenge
public import LocalPerfectoid.Questions.Q33.Descent
public import LocalPerfectoid.Questions.Q33.WittSheaf

/-! # Sheafiness on the full spectrum for Problem 33 -/

@[expose] public section
namespace ScottishBook.Question33

theorem solution : Statement :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hc he hp ht hQ h1 hl hP hr ↦
    ScottishThirtyThree.sheafy_of_filtered_retraction ha hc he hp ht hQ h1 hl hP hr

theorem completeness : Completeness :=
  fun p _ _ _ _ _ _ _ _ _ _ _ P _ ha ↦ ScottishThirtyThree.witt_topology p P ha

theorem sheafiness : Sheafiness := by
  intro p _ R _ _ _ _ _ _ _ _ _ P x hx
  obtain ⟨a, ha, _, _⟩ := ScottishThirtyThree.plus_data p P hx
  exact ⟨a, ha, LocalPerfectoid.ScottishBook.problem33 p P a (ha.symm ▸ hx)⟩

theorem general : General :=
  fun p _ S _ _ _ x _ ↦ LocalPerfectoid.ScottishBook.problem33_general p S x

end ScottishBook.Question33
