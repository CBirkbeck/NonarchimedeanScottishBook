module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.RationalOpen
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Perfect
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.Perfectoid.PerfectRing

/-!
# Problem 4: explicit challenge

For every odd prime, exhibit a complete stably uniform sheafy Tate domain
with a dense principal perfectoid open whose complement is one point, although
the whole ring is perfectoid at no prime. The existence statement and its
perfectoid neighbourhoods are defined below.

`spa`, presentation-limit spectra, stable uniformity, sheafiness and Tate
perfectoidness are standard TauCeti notions. Models here are actual isomorphisms
of pre-adic spaces, including presheaves and valuations. No project proof or
counterexample-construction module is imported.

## The problem as posed

Problem 4 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by David Hansen,
18 December 2015 (wording lightly edited):

Let `A` be a sheafy Tate ring, and suppose some dense Zariski-open subset of
some `Spa(A, A⁺)` is a perfectoid space. Is `A` perfectoid?

## What was known before

Kedlaya proposed a counterexample in April 2016, for `p > 2`: the ring
`K⟨T^(1/p^∞)⟩[T^(1/2)]`. In December 2016 he added that it is stably uniform and
that all its residue fields are perfectoid.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
universe u v

open CategoryTheory TopologicalSpace TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid TauCeti.ValuationSpectrum

namespace ScottishBook.Question04

def HasPerfectoidModel (p : ℕ) (X : PreAdicSpace.{0}) : Prop :=
  ∃ (B : Type) (_r : CommRing B) (_nt : Nontrivial B) (_ch : CharP B p)
    (_u : UniformSpace B) (_a : IsUniformAddGroup B) (_i : IsTopologicalRing B)
    (_t : IsTateRing B) (_c : CompleteSpace B) (_s : T2Space B)
    (Bplus : Subring B) (hB : IsRingOfIntegralElements Bplus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ Bplus),
    IsPerfectoidTateRing p B ∧ PerfectRing B p ∧ IsUniform B ∧ IsSheafyRing B ∧
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf Q Bplus) ∧
    Nonempty (X ≅ presentationLimitPreAdicSpace Q Bplus hB.isPowerBounded_of_mem hQ)

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A]

/-- The principal open D(t), defined by the support of each valuation. -/
def nonvanishing (t : A) : Set ↥(spa (powerBoundedSubring A)) :=
  {v | t ∉ v.val.supp}

/-- Every point of the principal open has an ambient rational neighbourhood
contained in that open and isomorphic to a nonempty perfectoid affinoid. -/
def PerfectoidOn (p : ℕ) (P : PairOfDefinition A) (t : A) : Prop :=
  let B := powerBoundedSubring A
  let X := presentationLimitPreAdicSpace P B
    (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
    P.le_powerBoundedSubring
  PreAdicSpace.isPreAdic X ∧
  ∀ v ∈ nonvanishing t, ∃ U ∈ spaRationalOpens B,
    v ∈ U ∧ (U : Set ↥(spa B)) ⊆ nonvanishing t ∧
    HasPerfectoidModel p (X.restrict (Opens.isOpenEmbedding (X := X.toTopCat) U))

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R),
    IsStablyUniform R ∧ IsUniform R ∧ IsSheafyRing R ∧
    (spa (powerBoundedSubring R)).Nonempty ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q R) ∧
    ∃ t : R, t ≠ 0 ∧ IsOpen (nonvanishing t) ∧ Dense (nonvanishing t) ∧
      (∃ z : spa (powerBoundedSubring R), (nonvanishing t)ᶜ = {z}) ∧
      ∀ P : PairOfDefinition R, PerfectoidOn p P t

end ScottishBook.Question04
end
