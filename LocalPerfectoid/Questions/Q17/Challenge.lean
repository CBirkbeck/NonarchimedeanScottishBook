module

public import LocalPerfectoid.Questions.Q17.OtherContraction
public import TauCeti.RingTheory.Huber.NoetherianType.Tate
public import TauCeti.RingTheory.Perfectoid.PerfectRing

/-!
# Problem 17: challenge

There are counterexamples both for strongly noetherian rings and for perfectoid rings. The targets concern the canonical completed rational localization map.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open LocalPerfectoid.Maximal TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBook.Question17

def StronglyNoetherian : Prop :=
  ∃ (A : Type) (_ : NormedCommRing A) (_ : IsDomain A) (_ : NormMulClass A)
      (_ : IsUltrametricDist A) (_ : CompleteSpace A) (_ : IsTateRing A)
      (_ : IsStronglyNoetherian A), FailedContraction A

def Perfectoid : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsDomain A) (_ : NormMulClass A)
      (_ : IsUltrametricDist A) (_ : CompleteSpace A) (_ : IsTateRing A)
      (_ : CharP A p) (_ : IsPerfectoidTateRing p A), FailedContraction A

end ScottishBook.Question17
end
