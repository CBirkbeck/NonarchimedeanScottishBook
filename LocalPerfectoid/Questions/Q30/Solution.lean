module

public import LocalPerfectoid.Questions.Q30.RangePreparation
public import LocalPerfectoid.Questions.Q30.MonicPrime
public import LocalPerfectoid.Questions.Q30.ZeroPrimary
public import LocalPerfectoid.Questions.Q30.AmbientDimension
public import LocalPerfectoid.Questions.Q30.MonicFamily
public import LocalPerfectoid.Questions.Q30.MonicField
public import LocalPerfectoid.Questions.Q30.MonicChart
public import LocalPerfectoid.Questions.Q30.PairPatching
public import LocalPerfectoid.Questions.Q30.Saturated
public import LocalPerfectoid.Questions.Q30.UniformExample
public import LocalPerfectoid.Questions.Q30.Shifted
public import LocalPerfectoid.Questions.Q30.Divisor
public import LocalPerfectoid.Questions.Q30.QuadraticFactor
public import LocalPerfectoid.Questions.Q30.UniformProjection
public import LocalPerfectoid.Questions.Q30.OrdinaryStalk
public import LocalPerfectoid.Questions.Q30.Ordinary
public import LocalPerfectoid.Questions.Q30.Dimension
public import LocalPerfectoid.Questions.Q30.Structure
public import LocalPerfectoid.Questions.Q30.Analytic
public import LocalPerfectoid.Questions.Q30.Noetherian
public import LocalPerfectoid.Questions.Q30.Difference
public import LocalPerfectoid.Questions.Q30.Point
public import LocalPerfectoid.Questions.Q30.Local
public import LocalPerfectoid.Questions.Q30.Expansion

public import LocalPerfectoid.Questions.Q30.ThirtyConstruction
public import LocalPerfectoid.Questions.Q30.Dense
public import LocalPerfectoid.Questions.Q30.ThirtyNextChart
public import LocalPerfectoid.Questions.Q30.ThirtyNextDifference
public import LocalPerfectoid.Questions.Q30.Challenge
public import LocalPerfectoid.Questions.Q30.ThirtyDual

@[expose] public section
noncomputable section

open ScottishThirty TauCeti TauCeti.ValuationSpectrum TauCeti.Huber Filter Topology

namespace ScottishBook.Question30

theorem solution : Statement := by
  exact @ScottishThirty.nonnoetherian_stalk_of_derivations

/-- For each prime the complete strongly noetherian Tate domain of dimension one has
a rank-one point of support zero with a zero-dimensional nonnoetherian
analytic local ring of countably infinite cotangent dimension. -/
theorem counterexample : Counterexample := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  let F := ZMod p
  have hs := Annulus.strongly_noetherian (F := F) p
  refine ⟨Annulus.A F, inferInstance, inferInstance, inferInstance, inferInstance,
    Annulus.domain, Annulus.dimension p, Annulus.artinian_quotient p,
    Annulus.char_p p, hs, Annulus.nonuniform p, Annulus.sheafy F,
    Annulus.sheafy_every F (isRingOfIntegralElements_powerBoundedSubring _),
    IsHuberRing.nonempty_pairOfDefinition, Annulus.x F, Annulus.support F,
    Annulus.rank_one F, fun P ↦ ?_⟩
  obtain ⟨hO,hS,hn⟩ := Annulus.analytic_stalk F P
  refine ⟨hO,hn,hS,?_⟩
  have hAp : ∀ ⦃a⦄, a ∈ powerBoundedSubring (Annulus.A F) → IsPowerBounded a :=
    fun _ hx ↦ mem_powerBoundedSubring.mp hx
  have : IsLocalRing (Annulus.GermRing F P hAp) := hS
  exact Annulus.stalk_structure F p P P.le_powerBoundedSubring hAp

end ScottishBook.Question30
end
