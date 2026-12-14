module

public import LocalPerfectoid.Questions.Q20.TwentyTopology

/-!
# The characteristic-p uniform completion question in Problem 20

We ask for more than the case of the seminormalization itself. Starting
with a finite C over A, we allow *every* integral C-algebra B satisfying
the intrinsic Swan condition. We do not require subintegrality, a
presentation in a total fraction ring or any finiteness assumption on B.
-/

@[expose] public section

open TauCeti.Huber TauCeti.Perfectoid ScottishTwenty

namespace ScottishBookQuestions

def Question20CharP (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CharP A p] [IsPerfectoidTateRing p A]
    (C : Type) [CommRing C] [Algebra A C] [Module.Finite A C]
    (B : Type) [CommRing B] [Algebra C B] [Algebra A B] [IsScalarTower A C B]
    [Algebra.IsIntegral C B],
    (∀ x y : B, x ^ 3 = y ^ 2 → ∃ z : B, z ^ 2 = x ∧ z ^ 3 = y) →
    ∀ (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)),
      letI : Algebra.IsIntegral A B := Algebra.IsIntegral.trans C
      PerfectoidCompletion B w p hw

end ScottishBookQuestions
