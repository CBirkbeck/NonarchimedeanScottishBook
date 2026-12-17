module

public import LocalPerfectoid.Questions.Q25.ResiduePath
public import LocalPerfectoid.Questions.Q25.DenseFractions
public import TauCeti.RingTheory.Huber.ValuedField

/-! # Perfectoid completed residue fields at arbitrary ranks -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open Function Topology Filter
open scoped Pointwise

variable {R : Type} [Field R] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    [v : Valued R Γ] [IsTateRing R]

/-- The valuation ring is bounded at any rank. Multiplication by one
pseudo-uniformizer sends every power-bounded element into it. -/
theorem uniform_valued_tate : IsUniform R := by
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  refine isUniform_iff.mpr (((isBounded_singleton w⁻¹).mul
    (isBounded_valuationSubring R)).subset ?_)
  intro x hx
  have hn := (show IsPowerBounded x from hx).isTopologicallyNilpotent_mul
    hw.isTopologicallyNilpotent
  have hmem := (isRingOfIntegralElements_valuationSubring R).mem_of_isTopologicallyNilpotent hn
  exact ⟨_, Set.mem_singleton _, x * w, hmem, by
    rw [mul_comm x]; exact inv_mul_cancel_left₀ hw.isUnit.ne_zero _⟩

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p B]

/-- The completed residue field at every adic point of a perfectoid
Tate ring is perfectoid. No restriction on the rank of the point is needed. -/
theorem perfectoid_residue (v : spa (powerBoundedSubring B)) :
    letI := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp v.property).1
    IsPerfectoidTateRing p (residueFieldValuation v.val).Completion := by
  let H := (residueFieldValuation v.val).Completion
  let g := residueFieldCompletionMap v.val
  have hc := ((mem_spa_iff _ _).mp v.property).1
  let _ := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion hc
  have hg : Continuous g := continuous_residueFieldCompletionMap hc
  have : IsUniform H := uniform_valued_tate
  apply dense_fractions p g hg
  refine dense_iff_inter_open.mpr fun U hU hu ↦ ?_
  obtain ⟨a, _, b, _, hb, h⟩ := dense_residue_quotients v dense_univ hU hu
  exact ⟨_, h, a, b, isUnit_iff_ne_zero.mpr hb, div_mul_cancel₀ _ hb⟩

end ScottishTwentyFive.Eventual.Local
end
