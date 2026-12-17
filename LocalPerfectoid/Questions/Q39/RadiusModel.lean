module

public import LocalPerfectoid.Questions.Q32.Strict
public import LocalPerfectoid.Questions.Q39.Affinoid

/-! # Coherent rings of definition after extending the value group

The constant inclusion of a Banach quotient in its Laurent extension
is isometric. A coherent open bounded model on the strict affinoid thus
contracts to an open bounded model on the original algebra.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Affinoid
open TauCeti TauCeti.Huber ScottishThirtyTwo.Laurent

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    {n : ℕ} (r : Fin n → ℝ) [hr : ∀ i, Fact (0 < r i)]
    (π : Disc K r →ₐ[K] B) (hc : Continuous π) (hs : Function.Surjective π)

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 75000

include hc hs in
/-- Coherence upstairs, and openness and boundedness on both rings.
Neither a perfectoid field nor a reduced quotient is required. -/
theorem radius_model :
    ∃ (I : Submodule ℚ ℝ) (S : Subring (Series B I)) (C : ℝ),
      IsOpen (S : Set (Series B I)) ∧ (∀ s ∈ S, ‖s‖ ≤ C) ∧ IsCoherentRing S ∧
      IsOpen ((S.comap (c I)) : Set B) ∧ Huber.IsBounded ((S.comap (c I)) : Set B) := by
  obtain ⟨I,hI⟩ := (valueSpace K).exists_isCompl
  let := field hI.disjoint
  let := over hI.disjoint B
  obtain ⟨_,_,S,_,t,hS,_,_,ho,hb,ht,_⟩ := exists_model (strict_quotient r hI π hc hs)
  obtain ⟨C,hC⟩ := ht.isBounded_iff_forall_norm_le.mp hb
  refine ⟨I,S,C,ho,hC,hS,ho.preimage (c_cont I),?_⟩
  refine (isBounded_closedBall_zero C).subset fun b h ↦ mem_closedBall_zero_iff.mpr ?_
  rw [←norm_c I b]
  exact hC _ h

end ScottishThirtyNine.Charts.Affinoid
end
