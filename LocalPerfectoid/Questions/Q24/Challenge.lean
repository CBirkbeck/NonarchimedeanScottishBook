module

public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.RingTheory.Perfectoid.Basic
public import TauCeti.RingTheory.Huber.Normed
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Problem 24: nonflat rational localization of a perfectoid domain

The entire witness is specified below. For every prime `p`, there is a complete
perfectoid Tate domain of characteristic `p` which is stably uniform and sheafy.
Multiplication by the nonzero element `z` is an isometry with closed image.
Nevertheless, `z` becomes zero on a nonempty rational open with a nonzero
perfectoid ring of sections, and the resulting algebra is not flat.

Here `rationalSubset (powerBoundedSubring A) T s` is the usual rational open
defined by the inequalities `v(t) ≤ v(s) ≠ 0` for `t ∈ T`. The standard
`ratLoc P T s h` is the separated completion of the corresponding rational
localization. The quantifier over every pair of definition `P` records that
the phenomenon is independent of this choice. Its denominator witness `h`
is included explicitly.

This strengthens the general negative answer to Problem 24 by requiring the
source and the nonzero rational localization to be perfectoid.

## The problem as posed

Problem 24 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 16 September 2016 (wording lightly edited):

Let `(A, A⁺) → (B, B⁺)` be a rational localization of Tate Huber pairs. Is
`A → B` necessarily flat?

## What was known before

Yes if `A` is strongly noetherian (Huber). If `A` is sheafy, a weaker property
called pseudoflatness holds. The general answer is no: a comment of 2019 by Alex
Mathers derives a counterexample from the Stacks Project, Tag 0AL8
(<https://stacks.math.columbia.edu/tag/0AL8>).

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

namespace ScottishBook.Question24

def Statement : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ (A : Type) (_r : NormedCommRing A) (_d : IsDomain A) (_ch : CharP A p)
        (_u : IsUltrametricDist A) (_c : CompleteSpace A) (_t : IsTateRing A),
      IsPerfectoidTateRing p A ∧ IsStablyUniform A ∧ IsSheafyRing A ∧
      ∃ (z : A) (T : Finset A) (s : A),
        z ≠ 0 ∧ Isometry (fun a : A ↦ z * a) ∧
        IsClosed (Ideal.span ({z} : Set A) : Set A) ∧
        Ideal.span (T : Set A) = ⊤ ∧ IsUnit s ∧
        (rationalSubset (powerBoundedSubring A) T s).Nonempty ∧
        ∀ P : PairOfDefinition A,
          ∃ h : P.HasDenominatorPower T s (Localization.Away s),
            Nontrivial (ratLoc P T s h) ∧
            IsPerfectoidTateRing p (ratLoc P T s h) ∧
            algebraMap A (ratLoc P T s h) z = 0 ∧
            ¬ Module.Flat A (ratLoc P T s h)

end ScottishBook.Question24
end
