module

public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.RingTheory.Perfectoid.Basic
public import TauCeti.RingTheory.Huber.Normed
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Problem 28: a strict multiplier vanishes on a rational open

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

The isometry and closed-image requirements make this a strict injective
multiplier before localization. This is the characteristic-p target;
additional mixed-characteristic results are exposed by the solution file.

## The problem as posed

Problem 28 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, from a question of Peter Scholze, 11 October 2017 (wording lightly
edited):

Are there a Huber pair `(A, A⁺)`, with `A` Tate or even perfectoid, and an
element `f ∈ A` such that `f` is not a zero-divisor and `fA` is closed, but `f`
restricts to zero on some rational subspace of `Spa(A, A⁺)`?

## What was known before

Scholze constructed a perfectoid ring `A` and an element `f` for which
multiplication by `f` is a strict inclusion on `A` but not on every rational
localization. Kedlaya–Liu II (arXiv:1602.06899), Example 2.4.2, say that an
example where `f` becomes a zero-divisor would be of great interest.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

namespace ScottishBook.Question28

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

end ScottishBook.Question28
end
