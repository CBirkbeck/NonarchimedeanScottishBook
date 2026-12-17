module

public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.StronglyNoetherian
public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# Problem 17: a maximal ideal can contract to a nonmaximal ideal

Both the strongly noetherian and the perfectoid versions have counterexamples.
The shared condition `FailedContraction` is defined here in full, including
the numerator set, denominator, pair of definition, and maximal ideal.

The standard `ratLoc P T s h` is the separated completion of the rational
localization in which the fractions `t/s`, for `t ∈ T`, are power-bounded.
The map `P.toCompletionLoc T s (Localization.Away s) h` is its canonical map
from `A`. The requirement that `T` generate the unit ideal makes this a
rational chart. The asserted maximal ideal has zero contraction, and this
zero ideal is explicitly required not to be maximal in `A`.

## The problem as posed

Problem 17 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, from a suggestion of Peter Wear, 11 January 2016 (wording lightly
edited):

Let `(A, A⁺) → (B, B⁺)` be a rational localization of adic Banach rings. Is the
contraction of a maximal ideal of `B` always a maximal ideal of `A`? What if `A`
is strongly noetherian, or perfectoid?

## What was known before

No, even in both special cases. Gabber's comment of 2016 takes
`A = ℤ_p[[t]][1/p]` and the localization `|t| ≥ 1`, then adjoins `p`-power roots
of `p` and `t` for the perfectoid case.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section

open TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBook.Question17

/-- A maximal ideal of a completed rational localization with nonmaximal
zero contraction to the original ring. All chart data are explicit. -/
def FailedContraction (A : Type) [NormedCommRing A] : Prop :=
  ∃ (T : Finset A) (s : A) (_hT : Ideal.span (T : Set A) = ⊤)
      (P : PairOfDefinition A)
      (h : P.HasDenominatorPower T s (Localization.Away s))
      (m : Ideal (ratLoc P T s h)),
    m.IsMaximal ∧
    m.comap (P.toCompletionLoc T s (Localization.Away s) h) = ⊥ ∧
    ¬ (m.comap (P.toCompletionLoc T s (Localization.Away s) h)).IsMaximal

def StronglyNoetherian : Prop :=
  ∃ (A : Type) (_ : NormedCommRing A) (_ : IsDomain A) (_ : NormMulClass A)
      (_ : IsUltrametricDist A) (_ : CompleteSpace A) (_ : IsTateRing A)
      (_ : IsStronglyNoetherian A), FailedContraction A

def Perfectoid : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsDomain A) (_ : NormMulClass A)
      (_ : IsUltrametricDist A) (_ : CompleteSpace A) (_ : IsTateRing A)
      (_ : CharP A p) (_ : IsPerfectoidTateRing p A), FailedContraction A

end ScottishBook.Question17
end
