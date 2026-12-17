module

public import LocalPerfectoid.Questions.Q27.PairReduced
public import LocalPerfectoid.Questions.Q27.StableFraction

/-! # Stable uniformity for the pair of discs -/

public section
namespace ScottishTwentySeven.Pair
open TauCeti.Huber

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (d : K) [hd : Fact (0 < ‖d‖ ∧ ‖d‖ < 1)]

/-- The complete ultrametric double is stably uniform. -/
theorem stable : IsStablyUniform (A d) :=
  stable_of_uniform_fraction (K := K) (R := A d) (affinoid d)
    (uniform_fraction_of_subdomain_reduced (K := K) (R := A d) (affinoid d) (by
      intro B _ _ φ U h
      exact subdomain_reduced d (B := B) (φ := φ) (U := U) h))

end ScottishTwentySeven.Pair
