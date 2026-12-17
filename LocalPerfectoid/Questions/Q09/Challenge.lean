module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.RingTheory.Huber.Uniform

/-!
# Problem 9: finite étale morphisms need not preserve stable uniformity

For a Huber pair `S`, the rational-section condition below says that the completed
ring of sections on every rational open of `Spa(S)` is uniform. The structure
presheaf `presentationLimitPresheaf P S.plus` is the usual one assembled from
completed rational localizations, with `P` a pair of definition for the topology.

The assertion being disproved is written out in full: a finite étale morphism
`f : S.Hom T` need not carry this condition from the source to the target. Here
`f.IsFiniteEtale` is the standard Huber-pair condition: its underlying ring map
is finite étale, the target has the finite module topology, and its plus ring is
the integral closure of the image of the source plus ring.

The counterexample is non-Tate and nonanalytic. The independent positive
target `TateStatement` imposes the Tate hypotheses on the two rings.
The analytic target only requires that the topologically nilpotent elements
of the base generate the unit ideal. None of the targets assumes completeness
or separatedness.
-/

@[expose] public section
noncomputable section
open TauCeti.Huber TauCeti.ValuationSpectrum Opposite
namespace ScottishBook.Question09

def Statement : Prop :=
  ¬ ∀ {A B : Type}
      [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
      [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
      (S : Pair A) (T : Pair B) (f : S.Hom T),
      f.IsFiniteEtale → ∀ (P : PairOfDefinition A) (Q : PairOfDefinition B),
        (∀ W ∈ spaRationalOpens S.plus,
          IsUniform ((presentationLimitPresheaf P S.plus).obj (op W))) →
        (∀ W ∈ spaRationalOpens T.plus,
          IsUniform ((presentationLimitPresheaf Q T.plus).obj (op W)))

/-- Ascent for Tate Huber pairs, on all completed rational sections. -/
def TateStatement : Prop :=
  ∀ {A B : Type}
      [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
      [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
      (S : Pair A) (T : Pair B) (f : S.Hom T),
      f.IsFiniteEtale → ∀ (P : PairOfDefinition A) (Q : PairOfDefinition B),
        (∀ W ∈ spaRationalOpens S.plus,
          IsUniform ((presentationLimitPresheaf P S.plus).obj (op W))) →
        (∀ W ∈ spaRationalOpens T.plus,
          IsUniform ((presentationLimitPresheaf Q T.plus).obj (op W)))

/-- Ascent for analytic Huber pairs, on all completed rational sections. -/
def AnalyticStatement : Prop :=
  ∀ {A B : Type}
      [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
      [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
      (S : Pair A) (T : Pair B) (f : S.Hom T),
      f.IsFiniteEtale → Ideal.span {a : A | IsTopologicallyNilpotent a} = ⊤ →
      ∀ (P : PairOfDefinition A) (Q : PairOfDefinition B),
        (∀ W ∈ spaRationalOpens S.plus,
          IsUniform ((presentationLimitPresheaf P S.plus).obj (op W))) →
        (∀ W ∈ spaRationalOpens T.plus,
          IsUniform ((presentationLimitPresheaf Q T.plus).obj (op W)))

end ScottishBook.Question09
end
