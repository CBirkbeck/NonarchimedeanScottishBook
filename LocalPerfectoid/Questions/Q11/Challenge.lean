module

public import LocalPerfectoid.Questions.Q11.ElevenMainDefinitions

/-!
# Problem 11: challenge

This is the separated Laurent-atlas and affinoid-test formulation of the classical rigid question. Its identification with the usual glued rigid category is explained in the proof note.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open TauCeti ScottishEleven

namespace ScottishBook.Question11

def Statement : Prop :=
  ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (_ : NormedAlgebra K L) (C : ℕ → Chart K 2),
      SeparatedDisc K 2 ∧ Separated C ∧ IsOpenImmersion C ∧ ScalarExtension C L ∧
      SeparatedDisc L 2 ∧ Separated (fun n ↦ (C n).baseChange L) ∧
      ¬ IsOpenImmersion (fun n ↦ (C n).baseChange L)

end ScottishBook.Question11
end
