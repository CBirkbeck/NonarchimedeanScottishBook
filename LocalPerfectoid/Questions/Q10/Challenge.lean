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
