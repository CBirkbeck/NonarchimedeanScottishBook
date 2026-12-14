module

public import LocalPerfectoid.Shared.OtherProblem8Definitions

/-!
# Problem 8: challenge

Sheafiness and uniformity of all completed rational sections are independent of the choice of integral elements. The statements allow general Huber rings.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

universe v
open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition
  TauCeti.ValuationSpectrum Opposite LocalPerfectoid.IntegralChoice

namespace ScottishBook.Question08

def Sheafiness : Prop :=
  ∀ {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
      [IsHuberRing A] {D B : Subring A}
      (hD : IsRingOfIntegralElements D) (hB : IsRingOfIntegralElements B),
    IsSheafyForEveryPresentation D ↔ IsSheafyForEveryPresentation B

def StableUniformity : Prop :=
  ∀ {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
      [IsHuberRing A] {D B : Subring A}
      (P Q : PairOfDefinition A)
    (hD : IsRingOfIntegralElements D) (hB : IsRingOfIntegralElements B),
    RationalSectionsUniform P D ↔ RationalSectionsUniform Q B

end ScottishBook.Question08
end
