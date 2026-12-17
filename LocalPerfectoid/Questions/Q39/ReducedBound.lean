module
public import LocalPerfectoid.Questions.Q39.LaurentReduced

/-! # Uniformity of reduced affinoids at arbitrary radii -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic
open TauCeti TauCeti.Huber ScottishThirtyTwo.Laurent

variable {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- A strictification by Laurent variables preserves reducedness. -/
theorem strict_reduced [IsReduced B] {I : Submodule ℚ ℝ}
    [NormedAlgebra K (Series B I)] (h : IsAffinoidAlgebra K (Series B I)) :
    IsReduced (Series B I) := by
  refine IsReduced.mk fun x hx ↦ (hasSum_proj x).unique
    (hasSum_zero.congr_fun fun i ↦ ?_)
  have hi := (nilpotent_coeff h (c I) (norm_c I) hx i).eq_zero
  change term i (coeff i x) = 0
  simp [hi,term,mono_zero]

variable [NormedAlgebra K B] {n : ℕ} (r : Fin n → ℝ) [hr : ∀ i, Fact (0 < r i)]
    (q : Disc K r →ₐ[K] B) (hc : Continuous q) (hs : Function.Surjective q)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

include hc hs in
/-- Every reduced Banach quotient of a disc of arbitrary positive
polyradius over a complete nontrivially valued field is uniform. -/
theorem radius_uniform [IsReduced B] : IsUniform B := by
  obtain ⟨I,hI⟩ := (valueSpace K).exists_isCompl
  let := field hI.disjoint
  let := over hI.disjoint B
  let := IsTateRing.of_normedAlgebra K B
  have hA := strict_quotient r hI q hc hs
  have := strict_reduced hA
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  obtain ⟨C,hC⟩ := (hw.map (c_cont I)).isBounded_iff_forall_norm_le.mp
    (isUniform_iff.mp hA.isUniform)
  refine isUniform_iff.mpr (hw.isBounded_iff_forall_norm_le.mpr ⟨C,fun x hx ↦ ?_⟩)
  rw [←norm_c I]
  exact hC _ (IsPowerBounded.map_of_isTateRing hx (c_cont I).continuousAt)

end ScottishThirtyNine.Charts.Intrinsic
end
