module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
public import TauCeti.RingTheory.Perfectoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing

/-!
# Problem 6: explicit challenge

The strengthened shared witness for Questions 6 and 21 is a complete stably
uniform sheafy Tate domain in characteristic p. All completed valued residue
fields are perfectoid, but the ring admits neither a perfectoid rational cover
nor a scalar-compatible retraction from any perfectoid Tate ring. The simple
existence in Question 6 already follows from the known seminormality obstruction.

Both failures are explicitly quantified. TauCeti supplies standard Tate and
perfectoid predicates, valuation spectra and the completed rational localisation
`ratLoc`. No project construction or solution is imported.

## The problem as posed

Problem 6 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by David Hansen,
18 December 2015 (wording lightly edited):

A Tate ring `A` is sousperfectoid if it has a continuous map to a perfectoid
Tate ring `B` that splits as a map of `A`-Banach modules. Is there a stably
uniform Tate ring that is not sousperfectoid?

## What was known before

Every sousperfectoid ring is stably uniform, hence sheafy. Kedlaya's comment
notes that a sousperfectoid ring must be seminormal. The example he proposed for
Problem 4 is stably uniform but not seminormal, so it already gives a positive
answer.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
universe u v

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid TauCeti.ValuationSpectrum

namespace ScottishBook.Question06

/-- Even the scalar law and retraction law alone are impossible over a
perfectoid Tate ring, at any prime. -/
def NoPerfectoidSplitting (R : Type) [CommRing R] : Prop :=
  ∀ (E : Type u) [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
    [IsTateRing E] [CompleteSpace E] [T2Space E] (q : ℕ) [Fact q.Prime] [IsPerfectoidTateRing q E]
    (f : R →+* E) (s : E → R),
    (∀ b, s (f b) = b) → (∀ b y, s (f b * y) = b * s y) → False

/-- No cover by perfectoid completed rational localisations, for any one
presentation and any index set in the base universe. -/
def NoPerfectoidCover (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsTateRing R] : Prop :=
  ∀ (P : PairOfDefinition R) (ι : Type) (L : ι → Finset R) (d : ι → R),
    (∀ i, IsOpen (Ideal.span (L i : Set R) : Set R)) →
    (∀ i, ∃ h : P.HasDenominatorPower (L i) (d i) (Localization.Away (d i)),
      IsPerfectoidTateRing p (ratLoc P (L i) (d i) h)) →
    spa (powerBoundedSubring R) ≠ ⋃ i, rationalSubset (powerBoundedSubring R) (L i) (d i)

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R),
    IsStablyUniform R ∧ IsUniform R ∧ IsSheafyRing R ∧
    (spa (powerBoundedSubring R)).Nonempty ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q R) ∧
    NoPerfectoidCover p R ∧ NoPerfectoidSplitting.{u} R ∧
    ∀ (v : Spv R) (hv : v.IsContinuous),
      letI := (isAnalyticPoint_of_isTateRing v).isTateRing_residueFieldCompletion hv
      IsPerfectoidTateRing p (residueFieldValuation v).Completion

end ScottishBook.Question06
end
