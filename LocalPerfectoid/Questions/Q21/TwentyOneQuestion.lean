module
public import Mathlib.Topology.Sheaves.Sheafify
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.Affinoid.TopologicallyFiniteType
public import TauCeti.RingTheory.Perfectoid.Field
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion
public import TauCeti.RingTheory.Etale.AdjoinRoot
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.Basic
public import TauCeti.RingTheory.Huber.Pair.Complete

/-! # Problem 21, the finite étale tower suggested by the proposer

The completed direct limit is specified by compatible topological embeddings,
density and completeness. We also impose density on the power-bounded elements.
The witness also has a point at which no neighbourhood has perfectoid
sections after ordinary sheafification as rings.
-/

@[expose] public section
namespace ScottishBookQuestions
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Topology

variable (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]

open TauCeti.Huber.PairOfDefinition

/-- At one point no restriction to a rational neighbourhood factors through
a perfectoid Tate ring with a continuous second arrow, at any prime. -/
def ObstructedPoint (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsTateRing R] : Prop :=
  ∃ x : spa (powerBoundedSubring R), ∀ (P : PairOfDefinition R) (q : Presentation P),
    x ∈ spaBasicOpen (powerBoundedSubring R) q.num q.den →
    ∀ (l : ℕ) [Fact l.Prime] (F : Type) [CommRing F] [UniformSpace F] [IsUniformAddGroup F]
      [IsTopologicalRing F] [IsTateRing F] [CompleteSpace F] [T2Space F]
      [IsPerfectoidTateRing l F] (u : R →+* F),
    letI := locUniformSpace P q.num q.den _ q.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    ∀ v : F →+* UniformSpace.Completion (Localization.Away q.den),
      Continuous v → v.comp u ≠ toCompletionLoc P q.num q.den _ q.hasDenominatorPower

open CategoryTheory TopologicalSpace Opposite in
/-- Obstruction on the ordinary sheafification of the underlying ring
presheaf. The comparison is allowed to be an abstract ring isomorphism. -/
def SheafifiedObstruction (R : Type) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsTateRing R] : Prop :=
  ∃ x : spa (powerBoundedSubring R), ∀ P : PairOfDefinition R,
    ∀ U : Opens ↥(spa (powerBoundedSubring R)), x ∈ U →
    ∀ (B : Type) [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
      [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
      (q : ℕ) [Fact q.Prime] [IsPerfectoidTateRing q B],
      ¬ Nonempty (B ≃+* (CategoryTheory.sheafify
        (Opens.grothendieckTopology ↥(spa (powerBoundedSubring R)))
        (presentationLimitPresheafInCommRingCat P (powerBoundedSubring R))).obj (op U))

/-- A counterexample with finite free étale transitions of affinoid algebras. -/
def EtaleTowerCounterexample : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
    (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R)
    (D : ℕ → Type) (_ : ∀ i, CommRing (D i)) (_ : ∀ i, Algebra K (D i))
    (_ : ∀ i, UniformSpace (D i)) (_ : ∀ i, IsUniformAddGroup (D i))
    (_ : ∀ i, IsTopologicalRing (D i)) (_ : ∀ i, IsTateRing (D i))
    (_ : ∀ i, CompleteSpace (D i)) (_ : ∀ i, T2Space (D i))
    (t : ∀ i, D i →+* D (i + 1)) (ι : ∀ i, D i →+* R),
    (∀ i, IsAffinoidAlgebra K (D i)) ∧
    (∀ i, IsTopologicallyFiniteType (algebraMap K (D i))) ∧
    (∀ i, Continuous (t i)) ∧
    (∀ i a, t i (algebraMap K (D i) a) = algebraMap K (D (i + 1)) a) ∧
    (∀ i, letI := (t i).toAlgebra
          Module.Finite (D i) (D (i + 1)) ∧ Module.Free (D i) (D (i + 1)) ∧
          Algebra.Etale (D i) (D (i + 1))) ∧
    (∀ i, IsStablySheafyRing.{0, 0} (D i)) ∧
    (∀ i, ∃ f : (Pair.powerBounded (D i)).Hom (Pair.powerBounded (D (i + 1))),
      f.toRingHom = t i ∧ f.IsFiniteEtale) ∧
    (∀ i, IsEmbedding (ι i)) ∧ (∀ i, (ι (i + 1)).comp (t i) = ι i) ∧
    (∀ i a, IsPowerBounded (ι i a) ↔ IsPowerBounded a) ∧
    Dense (⋃ i, Set.range (ι i)) ∧
    Dense {x : powerBoundedSubring R | ∃ i, ∃ y : powerBoundedSubring (D i), ι i y = x} ∧
    CharP R p ∧ IsUniform R ∧ ObstructedPoint R ∧
    SheafifiedObstruction R ∧ (spa (powerBoundedSubring R)).Nonempty ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q R) ∧
    ∀ v : spa (powerBoundedSubring R),
      letI := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion
        ((mem_spa_iff _ _).mp v.property).1
      IsPerfectoidTateRing p (residueFieldValuation v.val).Completion

end ScottishBookQuestions
