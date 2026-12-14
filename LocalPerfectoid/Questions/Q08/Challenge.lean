module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation
public import TauCeti.RingTheory.Huber.Uniform
public import TauCeti.RingTheory.Huber.RingOfDefinition

/-!
# Problem 8: explicit challenge

The statements allow general Huber rings. TauCeti's
`IsSheafyForEveryPresentation B` asserts sheafiness of the completed rational
structure presheaf for every compatible pair of definition.
`presentationLimitPresheaf` is that presheaf and `spaRationalOpens` its rational
basis. Uniformity is expanded directly over every rational open below.
No bespoke proposition or project proof is imported.

## The problem as posed

Problem 8 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 18 December 2015 (wording lightly edited):

Let `(A, A⁺)` be a Huber pair. Is the property of being sheafy, or stably
uniform, independent of the choice of `A⁺`?

## What was known before

Yes to both. The comments give arguments by Hansen (2015) for stable uniformity
and by Gabber (2016) for sheafiness.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
universe u v

open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum Opposite

namespace ScottishBook.Question08

/-- Sheafiness is unchanged on replacing the ring of integral elements. -/
def Sheafiness : Prop :=
  ∀ {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
      [IsHuberRing A] {D B : Subring A}
      (hD : IsRingOfIntegralElements D) (hB : IsRingOfIntegralElements B),
    IsSheafyForEveryPresentation D ↔ IsSheafyForEveryPresentation B

/-- Uniformity of every completed rational section is independent of the
integral elements and of the pair of definition presenting the sections. -/
def StableUniformity : Prop :=
  ∀ {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
      [IsHuberRing A] {D B : Subring A}
      (P Q : PairOfDefinition A)
      (hD : IsRingOfIntegralElements D) (hB : IsRingOfIntegralElements B),
    (∀ W ∈ spaRationalOpens D, IsUniform ((presentationLimitPresheaf P D).obj (op W))) ↔
    (∀ W ∈ spaRationalOpens B, IsUniform ((presentationLimitPresheaf Q B).obj (op W)))

end ScottishBook.Question08
end
