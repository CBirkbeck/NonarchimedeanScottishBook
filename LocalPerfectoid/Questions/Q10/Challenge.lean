module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Analytic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.RingTheory.Huber.Normed

/-!
# Problem 10: an analytic spectrum does not force a Tate ring

A complete nonarchimedean normed Huber domain can have a nonempty adic spectrum
all of whose points are analytic, while having no topologically nilpotent unit.

The standard Huber-pair structure `S : Pair R` specifies an open, integrally
closed plus subring of the power-bounded elements of `R`. The spectrum
`spa S.plus` consists of the continuous valuations bounded by one on that plus
subring. An analytic point is one whose support is not an open ideal. Since
`R` is already required to be a Huber ring, `¬ IsTateRing R` says precisely that
it has no topologically nilpotent unit.

## The problem as posed

Problem 10 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 18 December 2015 (wording lightly edited):

Let `(A, A⁺)` be a Huber pair such that `Spa(A, A⁺)` is analytic, i.e. no point
carries a trivial valuation. Is `A` necessarily Tate?

## What was known before

No. Kedlaya gave a counterexample in December 2016, a quotient of a weighted
Tate algebra by the ideal `(ax+by-1)`; Gabber suggested essentially the same
one. The spectrum is analytic exactly when the topologically nilpotent elements
generate the unit ideal (Kedlaya–Liu I, arXiv:1301.0792, Remark 2.3.9).

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section

open TauCeti.Huber TauCeti.ValuationSpectrum

namespace ScottishBook.Question10

def Statement : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : IsUltrametricDist R)
      (_ : CompleteSpace R) (_ : IsHuberRing R) (S : Pair R),
      ¬ IsTateRing R ∧ (spa S.plus).Nonempty ∧ ∀ v ∈ spa S.plus, IsAnalyticPoint v

end ScottishBook.Question10
end
