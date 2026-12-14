module

public import LocalPerfectoid.Questions.Q03.InvariantRoots

/-!
# Problem 3: challenge

Continuous finite-group invariants of a complete Hausdorff perfectoid Tate ring are perfectoid, including group orders divisible by the prime.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

universe u v
open TauCeti TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBook.Question03

def Statement : Prop :=
  ∀ {A : Type u} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
      (G : Type v) [Group G] [MulSemiringAction G A] [ContinuousConstSMul G A]
      [Finite G] [IsUniformAddGroup A] (p : ℕ) [hp : Fact p.Prime]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A],
    IsPerfectoidTateRing p (FixedPoints.subring A G)

end ScottishBook.Question03
end
