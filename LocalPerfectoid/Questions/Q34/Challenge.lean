module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid
public import TauCeti.RingTheory.Huber.Pair.PowerBounded
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.Huber.TensorProduct.Pushout
public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# Problem 34: explicit challenge

For every odd prime, exhibit a morphism of complete Tate domains with perfectoid base, uniform
sections on the total space and perfectoid completed fibres at every point,
but no perfectoid atlas on the total space. All quantifiers and bespoke
fibre/atlas predicates are written below.

The completed residue pair retains higher-rank valuation data.
`IsCompletedPushout` is TauCeti's completed Huber-pair pushout; `IsPullback`
is the pullback in adic spaces. `ofPair` and `comapOfPair` are the standard
associated space and induced morphism. The map is not asserted finite.
No project construction or proof module is imported.

## The problem as posed

Problem 34 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 10 September 2020 (wording lightly edited):

Let `Y → X` be a morphism of adic spaces such that `X` is perfectoid, `Y` is
uniform, and the fibre over each point of `X` is perfectoid. Is `Y` perfectoid?

## What was known before

Kedlaya's comment says yes if `X` is affinoid perfectoid, `Y` is affinoid and
uniform, and each fibre is affinoid perfectoid. The list gives no proof or
reference. We found no other work on the question.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
universe u v

open CategoryTheory TopologicalSpace Opposite TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid TauCeti.ValuationSpectrum TauCeti.AdicSpace

namespace ScottishBook.Question34

/-- An affinoid perfectoid model, using an arbitrary ring of integral elements,
and an isomorphism of pre-adic spaces including their presheaf and valuations. -/
def PerfectoidModel (X : PreAdicSpace.{0}) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (S : Pair B) (P : PairOfDefinition B) (hP : P.ringOfDefinition ≤ S.plus),
    (∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q B) ∧
    Nonempty (X ≅ presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP)

/-- Every point belongs to an open admitting an affinoid perfectoid model. -/
def PerfectoidAtlas (X : PreAdicSpace.{0}) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ PerfectoidModel (X.restrict U.isOpenEmbedding)

def UniformSections (X : PreAdicSpace.{0}) : Prop :=
  ∀ U : Opens X, IsUniform (X.toPresheafedSpace.presheaf.obj (op U)).obj

section CompletedFibres

variable {R S : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
  [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [IsTateRing S] [CompleteSpace S] [T2Space S] {P : Pair R} {Q : Pair S}

/-- Perfectoid completed Huber-pair fibres above every point, without rank restriction. -/
def PerfectFibres (p : ℕ) (u : Pair.Hom P Q) : Prop :=
  ∀ x : spa P.plus,
    letI := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp x.property).1
    ∃ (E : Type) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsTateRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (W : Pair E) (a : Pair.Hom Q W) (j : Pair.Hom (residueFieldCompletionPair x.val) W),
      IsCompletedPushout u (residueFieldCompletionHom P x) a j ∧
      IsPerfectoidTateRing p E ∧ IsSheafyForEveryPresentation W.plus

/-- Fibre products over completed residue spaces in the category of adic spaces. -/
def AdicPerfectFibres (p : ℕ) (hP : IsSheafyForEveryPresentation P.plus)
    (hQ : IsSheafyForEveryPresentation Q.plus) (u : Pair.Hom P Q) : Prop :=
  ∀ x : spa P.plus,
    letI := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp x.property).1
    ∃ (E : Type) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsTateRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (W : Pair E) (a : Pair.Hom Q W) (j : Pair.Hom (residueFieldCompletionPair x.val) W)
      (hW : IsSheafyForEveryPresentation W.plus)
      (hH : IsSheafyForEveryPresentation (residueFieldCompletionPair x.val).plus),
      IsPerfectoidTateRing p E ∧ PerfectoidAtlas (ofPair W hW).obj ∧
      IsPullback (comapOfPair hQ hW a) (comapOfPair hH hW j)
        (comapOfPair hP hQ u) (comapOfPair hP hH (residueFieldCompletionHom P x))

end CompletedFibres

def Statement : Prop :=
  ∀ (p : ℕ) (h : p.Prime) (hne : p ≠ 2),
    letI : Fact p.Prime := ⟨h⟩
    ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
      (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R)
      (S : Type) (_ : NormedCommRing S) (_ : IsDomain S) (_ : CharP S p)
      (_ : IsUltrametricDist S) (_ : CompleteSpace S) (_ : IsTateRing S)
      (hR : IsSheafyForEveryPresentation (Pair.powerBounded R).plus)
      (hS : IsSheafyForEveryPresentation (Pair.powerBounded S).plus)
      (u : Pair.Hom (Pair.powerBounded R) (Pair.powerBounded S)),
      IsPerfectoidTateRing p R ∧ IsStablyUniform S ∧ IsUniform S ∧ Isometry u.toRingHom ∧
      UniformSections (ofPair (Pair.powerBounded S) hS).obj ∧
      PerfectoidAtlas (ofPair (Pair.powerBounded R) hR).obj ∧
      PerfectFibres p u ∧ AdicPerfectFibres p hR hS u ∧
      (∀ (v : Spv S) (hv : v.IsContinuous),
        letI := (isAnalyticPoint_of_isTateRing v).isTateRing_residueFieldCompletion hv
        IsPerfectoidTateRing p (residueFieldValuation v).Completion) ∧
      ¬ PerfectoidAtlas (ofPair (Pair.powerBounded S) hS).obj

end ScottishBook.Question34
end
