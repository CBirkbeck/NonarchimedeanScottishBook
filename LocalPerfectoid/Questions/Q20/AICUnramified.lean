module

public import LocalPerfectoid.Questions.Q20.AICFinite
public import LocalPerfectoid.Questions.Q20.SwanLocalization

/-! # Reduction of formal unramifiedness to the local surjectivity theorem -/

@[expose] public section

noncomputable section

namespace ScottishTwenty.Ordinary

open TauCeti Function

/-- For a finite Swan-seminormal algebra over an absolutely integrally closed
ring, it suffices to prove surjectivity when both rings are local. -/
theorem aic_unramified_of_local
    (h : ∀ (R S : Type) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      [Algebra R S] [Module.Finite R S] [IsAbsolutelyIntegrallyClosed R],
      SwanSeminormal S → Surjective (algebraMap R S))
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    [IsAbsolutelyIntegrallyClosed A] (hs : SwanSeminormal B) :
    Algebra.FormallyUnramified A B := by
  apply Algebra.formallyUnramified_iff_forall.mpr
  intro x
  let q := x.asIdeal
  let p := q.under A
  let R := Localization.AtPrime p
  let S := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsAbsolutelyIntegrallyClosed R := aic_local A p
  have : Module.Finite R S := finite_at_prime p q
  have : Algebra.FormallyUnramified A R :=
    Algebra.FormallyUnramified.of_isLocalization p.primeCompl
  exact Algebra.FormallyUnramified.of_surjective (IsScalarTower.toAlgHom A R S)
    (h R S (swan_localization q.primeCompl hs))

end ScottishTwenty.Ordinary

end
