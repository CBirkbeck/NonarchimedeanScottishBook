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

public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.Affinoid.TopologicallyFiniteType
public import TauCeti.RingTheory.Perfectoid.Field
public import TauCeti.RingTheory.Etale.AdjoinRoot
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.Basic
public import TauCeti.RingTheory.Huber.Pair.Complete
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap

/-!
# Problem 21: explicit challenge

Perfectoid completed residue fields alone do not suffice. The first target
writes out the strengthened counterexample, including both nonexistence
properties. The second is the simultaneous-root criterion for complete uniform
Tate rings in characteristic p. The third asks for the finite étale tower itself,
including sheafiness of its completed limit.
Every extra predicate used below is defined in this file; Tate rings,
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
perfectoid residue fields, but is not perfectoid. Kedlaya singles out completed
direct limits of finite étale towers of affinoid algebras over a perfectoid
field as an important special case.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
universe u v

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid
  TauCeti.ValuationSpectrum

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
      [_hp : Fact p.Prime] [CompleteSpace A] [T2Space A] [IsUniform A] [CharP A p]
      (_hr : PerfectoidResidues S p) (π : A) (_hπ : IsPseudoUniformizer π),
    IsPerfectoidTateRing p A ↔ SimultaneousRoots S p π

open Topology TopologicalSpace Opposite

def toStage {R A : Type} [CommRing R] [CommRing A] [TopologicalSpace R] [TopologicalSpace A]
    [IsTopologicalRing R] [IsTopologicalRing A] [IsTateRing R] [IsTateRing A]
    (φ : A →+* R) (hc : Continuous φ) :
    ↥(spa (powerBoundedSubring R)) → ↥(spa (powerBoundedSubring A)) :=
  spaComap φ hc _ _ (fun _ ha ↦ mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp ha).map_of_isTateRing hc.continuousAt))

/-- No open neighbourhood at one point has a ring of analytic sections
abstractly isomorphic to any perfectoid Tate ring, at any prime. -/
def NoPerfectoidNeighbourhood (R : Type) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsTateRing R] : Prop :=
  ∃ x : spa (powerBoundedSubring R), ∀ P : PairOfDefinition R,
    ∀ U : Opens ↥(spa (powerBoundedSubring R)), x ∈ U →
    ∀ (B : Type) [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
      [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
      (q : ℕ) [Fact q.Prime] [IsPerfectoidTateRing q B],
      ¬ Nonempty (B ≃+* (presentationLimitPresheafInCommRingCat P
        (powerBoundedSubring R)).obj (op U))

/-- The same tower has finite étale transitions, stably uniform completed
limit, perfectoid completed residue fields and an obstruction on open sets. -/
def SheafyTower (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
    (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R)
    (D : ℕ → Type) (_ : ∀ i, CommRing (D i)) (_ : ∀ i, Algebra K (D i))
    (_ : ∀ i, UniformSpace (D i)) (_ : ∀ i, IsUniformAddGroup (D i))
    (_ : ∀ i, IsTopologicalRing (D i)) (_ : ∀ i, IsTateRing (D i))
    (_ : ∀ i, CompleteSpace (D i)) (_ : ∀ i, T2Space (D i))
    (u : ∀ i j, i ≤ j → D i →+* D j) (ι : ∀ i, D i →+* R)
    (hu : ∀ i j h, Continuous (u i j h)) (hi : ∀ i, IsEmbedding (ι i)),
    let t := fun i ↦ u i (i + 1) (Nat.le_succ i)
    (∀ i j h, (ι j).comp (u i j h) = ι i) ∧
    (∃ e : ↥(spa (powerBoundedSubring R)) ≃ₜ
      {w : ∀ i, ↥(spa (powerBoundedSubring (D i))) |
        ∀ i j (h : i ≤ j), toStage (u i j h) (hu i j h) (w j) = w i},
      ∀ x i, (e x).val i = toStage (ι i) (hi i).continuous x) ∧
    (∀ i, IsAffinoidAlgebra K (D i)) ∧
    (∀ i, IsTopologicallyFiniteType (algebraMap K (D i))) ∧
    (∀ i a, t i (algebraMap K (D i) a) = algebraMap K (D (i + 1)) a) ∧
    (∀ i, letI := (t i).toAlgebra
          Module.Finite (D i) (D (i + 1)) ∧ Module.Free (D i) (D (i + 1)) ∧
          Algebra.Etale (D i) (D (i + 1))) ∧
    (∀ i, IsStablySheafyRing.{0, 0} (D i)) ∧
    (∀ i, ∃ f : (Pair.powerBounded (D i)).Hom (Pair.powerBounded (D (i + 1))),
      f.toRingHom = t i ∧ f.IsFiniteEtale) ∧
    (∀ i a, IsPowerBounded (ι i a) ↔ IsPowerBounded a) ∧
    Dense (⋃ i, Set.range (ι i)) ∧
    Dense {x : powerBoundedSubring R | ∃ i, ∃ y : powerBoundedSubring (D i), ι i y = x} ∧
    CharP R p ∧ IsStablyUniform R ∧ IsSheafyRing R ∧
    (∀ S : Subring R, IsRingOfIntegralElements S → IsSheafyForEveryPresentation S) ∧
    NoPerfectoidNeighbourhood R ∧ (spa (powerBoundedSubring R)).Nonempty ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q R) ∧
    ∀ v : spa (powerBoundedSubring R),
      letI := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion
        ((mem_spa_iff _ _).mp v.property).1
      IsPerfectoidTateRing p (residueFieldValuation v.val).Completion

def TowerStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [CharP K p] [IsPerfectoidField p K], SheafyTower p K) ∧
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (_ : CharP K p), IsPerfectoidField p K ∧ SheafyTower p K

end ScottishBook.Question21
end
