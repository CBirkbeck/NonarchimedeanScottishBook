module

public import LocalPerfectoid.Questions.Q10.OtherLaurent
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support

/-!
# Problem 10: challenge

A complete Huber domain can have a nonempty analytic spectrum without a topologically nilpotent unit.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open TauCeti.Huber TauCeti.ValuationSpectrum

namespace ScottishBook.Question10

def Statement : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : IsUltrametricDist R)
      (_ : CompleteSpace R) (_ : IsHuberRing R) (S : Pair R),
      ¬ IsTateRing R ∧ (spa S.plus).Nonempty ∧ ∀ v ∈ spa S.plus, IsAnalyticPoint v

end ScottishBook.Question10
end
