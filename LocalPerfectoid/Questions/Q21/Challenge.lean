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
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence

/-!
# Problem 21: explicit challenge

Perfectoid completed residue fields alone do not suffice. The first target
writes out the strengthened counterexample, including both nonexistence
properties. The second is the simultaneous-root criterion for complete uniform
Tate rings in characteristic p. The motivating finite-etale tower case remains
separate. Every extra predicate used below is defined in this file; Tate rings,
completed residue valuations, rational localisation and perfectoidness are the
standard TauCeti notions.

## The problem as posed

Problem 21 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 28 April 2016 (wording lightly edited):

Let `(A, A⁺)` be a Huber pair such that every point of `X = Spa(A, A⁺)` has
perfectoid residue field. Under what conditions is `X` a perfectoid space, or
`A` a perfectoid ring?

## What was known before

Some condition is needed: Kedlaya's example for Problem 4 is stably uniform with
perfectoid residue fields, but is not perfectoid. He singles out completed
direct limits of finite étale towers of affinoid algebras over a perfectoid
field as an important special case.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
universe u v

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid TauCeti.ValuationSpectrum

namespace ScottishBook.Question21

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

def Counterexample : Prop :=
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

section Roots
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] (S : Pair A) (p : ℕ)

/-- Approximate the roots themselves inside the completed valued fields. -/
def SimultaneousRoots (π : A) : Prop :=
  ∀ a : powerBoundedSubring A, ∃ b : powerBoundedSubring A, ∀ x : spa S.plus,
    ∀ y : (residueFieldValuation x.val).Completion,
      y ^ p = residueFieldCompletionMap x.val (a : A) →
      Valued.v (y - residueFieldCompletionMap x.val (b : A)) ≤ x.val.valuation π

def PerfectoidResidues : Prop :=
  ∀ x : spa S.plus,
    letI := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp x.property).1
    IsPerfectoidTateRing p (residueFieldValuation x.val).Completion

end Roots

/-- The characteristic-p criterion requires simultaneous, globally represented
approximations to roots, not merely perfectoid completed residue fields. -/
def RootCriterion : Prop :=
  ∀ {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [IsTateRing A] (S : Pair A) (p : ℕ)
      [hp : Fact p.Prime] [CompleteSpace A] [T2Space A] [IsUniform A] [CharP A p]
      (hr : PerfectoidResidues S p) (π : A) (hπ : IsPseudoUniformizer π),
    IsPerfectoidTateRing p A ↔ SimultaneousRoots S p π

end ScottishBook.Question21
end
