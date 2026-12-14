module

public import LocalPerfectoid.Questions.Q32.IndIdeals32

/-!
# Problem 32: challenge

The coefficient algebra is any strict Tate affinoid algebra over the perfectoid field, including singular and nonreduced algebras. Arbitrary real polyradii are outside this convention.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor
open LocalPerfectoid.ScottishBook LocalPerfectoid.ScottishBook.Desc32 LocalPerfectoid.ScottishBook.Ind32

namespace ScottishBook.Question32

def Statement : Prop :=
  ∀ (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
      [IsTateRing A] [CompleteSpace A] [T2Space A] [Algebra K A]
      (hA : Continuous (algebraMap K A)) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
      [IsPerfectoidTateRing p A]
      {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] (hB : IsAffinoidAlgebra K B),
    letI := IsAdicHom.of_isTateRing hA
    letI := IsTateRing.of_normedAlgebra K B
    letI := tensorDiscAdic K B
    IsSheafyRing (CompletedTensor K A B)

end ScottishBook.Question32
end
