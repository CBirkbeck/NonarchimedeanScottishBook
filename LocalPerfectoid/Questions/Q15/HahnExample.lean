module

public import LocalPerfectoid.Questions.Q15.HahnPerfect
public import LocalPerfectoid.Questions.Q15.Positive

/-! # Positive examples for Witt coherence over nonfield valuation rings -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open TauCeti UniformSpace
open scoped NormedField Valued

set_option maxHeartbeats 1200000

variable (p : ℕ) [hp : Fact p.Prime]

/-- A pth root of an integral element in a perfect field is integral. -/
theorem integral_perfect (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CharP K p] [PerfectRing K p] :
    CharP (Valued.integer K) p ∧ PerfectRing (Valued.integer K) p ∧ ¬ IsField (Valued.integer K) := by
  have hc : CharP (Valued.integer K) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (Subtype.ext (CharP.cast_eq_zero K p))
  refine ⟨hc,?_,?_⟩
  · apply PerfectRing.ofSurjective
    intro x
    obtain ⟨y,hy⟩ := (PerfectRing.bijective_frobenius (R := K) (p := p)).2 (x:K)
    change y^p = (x:K) at hy
    have hym : y ∈ Valued.integer K := by
      rw [Valued.integer.mem_iff_norm_le_one,
        ← pow_le_one_iff_of_nonneg (norm_nonneg y) hp.out.ne_zero,← norm_pow,hy]
      exact Valued.integer.mem_iff_norm_le_one.mp x.property
    exact ⟨⟨y,hym⟩,Subtype.ext hy⟩
  · intro h
    obtain ⟨a,ha,hne⟩ := Valued.integer.exists_mem_maximalIdeal_coe_ne_zero (K := K)
    rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp h] at ha
    exact hne (congrArg Subtype.val (Ideal.mem_bot.mp ha))

private theorem completion_spherical (K : Type) [MetricSpace K] [SphericallyCompleteSpace K] :
    SphericallyCompleteSpace (Completion K) := by
  have := SphericallyCompleteSpace.completeSpace K
  have hi : Isometry ((↑) : K → Completion K) := Completion.coe_isometry
  have hs : Function.Surjective ((↑) : K → Completion K) := by
    intro x
    change x ∈ Set.range ((↑) : K → Completion K)
    rw [← hi.isClosedEmbedding.isClosed_range.closure_eq]
    exact Completion.denseRange_coe x
  exact (hi.sphericallyCompleteSpace_iff hs).mp inferInstance

/-- For every prime, the integer ring of the full real Hahn series field
over the prime field is a nonfield example with coherent Witt vectors. -/
theorem positive_example :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V)
      (_ : CharP V p) (_ : PerfectRing V p), ¬ IsField V ∧ IsCoherentRing (WittVector p V) := by
  obtain ⟨K,_,_,_,_,_,hK⟩ := positive_field p
  obtain ⟨hc,hp',hn⟩ := integral_perfect p K
  have := completion_spherical K
  exact ⟨Valued.integer K,inferInstance,inferInstance,inferInstance,hc,hp',hn,
    witt_integer K hK p⟩

end ScottishFifteen
end
