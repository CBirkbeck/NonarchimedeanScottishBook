module

public import LocalPerfectoid.Questions.Q30.Disc
import LocalPerfectoid.Questions.Q30.MonicShift

/-!
# Convergence of polynomial truncations in the restricted disc

The tail estimate holds for every finite subset of exponents. Thus the
monomials sum to the original series in Gauss norm, even if the base is
incomplete. Closed subrings containing the variable can be tested on the
constant coefficients of individual monomials.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Disc
open Filter Topology

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]

theorem entry_truncation (f : Series R) (s : Finset ℕ) (k : ℕ) :
    entry k (∑ i ∈ s, C (entry i f) * X ^ i) = if k ∈ s then entry k f else 0 := by
  have h (i : ℕ) : entry k ((X : Series R) ^ i) = if k = i then 1 else 0 := by
    rw [← poly_X,← map_pow,entry_poly,Polynomial.coeff_X_pow]
  simp only [map_sum,entry_C_mul,h,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]

/-- A uniform estimate on omitted coefficients is exactly the same
estimate on the error, with no loss from summation. -/
theorem truncation_error_iff (f : Series R) (s : Finset ℕ) {ε : ℝ} (he : 0 < ε) :
    ‖f - ∑ i ∈ s, C (entry i f) * X ^ i‖ < ε ↔ ∀ k ∉ s, ‖entry k f‖ < ε := by
  constructor
  · intro h k hk
    have hb := (entry_bound k _).trans_lt h
    rwa [map_sub,entry_truncation,ite_eq_right hk,sub_zero] at hb
  · intro h
    obtain ⟨k,hk⟩ := exists_entry_norm (f - ∑ i ∈ s, C (entry i f) * X ^ i)
    rw [← hk,map_sub,entry_truncation]
    split
    · rwa [sub_self,norm_zero]
    · rw [sub_zero]
      exact h _ ‹_›

theorem hasSum_entries (f : Series R) : HasSum (fun k ↦ C (entry k f) * X ^ k) f := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (entry_null f) ε he)
  refine eventually_atTop.mpr ⟨Finset.range N,fun s hs ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  apply (truncation_error_iff f s he).mpr
  intro k hk
  simpa using hN k (le_of_not_gt fun h ↦ hk (hs (Finset.mem_range.mpr h)))

theorem tendsto_truncations (f : Series R) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, C (entry k f) * X ^ k) atTop (𝓝 f) :=
  (hasSum_entries f).tendsto_sum_nat

/-- For a closed additive subgroup only the individual monomials
have to belong to the subgroup. -/
theorem mem_of_terms (B : AddSubgroup (Series R)) (hB : IsClosed (B : Set (Series R)))
    (f : Series R) (hf : ∀ k, C (entry k f) * X ^ k ∈ B) : f ∈ B :=
  hB.mem_of_tendsto (tendsto_truncations f)
    (Eventually.of_forall fun _ ↦ B.sum_mem fun i _ ↦ hf i)

theorem mem_of_entries (B : Subring (Series R)) (hB : IsClosed (B : Set (Series R)))
    (hx : X ∈ B) (f : Series R) (hf : ∀ k, C (entry k f) ∈ B) : f ∈ B :=
  mem_of_terms B.toAddSubgroup hB f (fun k ↦ B.mul_mem (hf k) (B.pow_mem hx k))

/-- To prove density of a subring it suffices to approximate the
coordinate and the individual constants. -/
theorem dense_of_constants (B : Subring (Series R))
    (hx : X ∈ closure (B : Set (Series R)))
    (hc : ∀ a : R, C a ∈ closure (B : Set (Series R))) : Dense (B : Set (Series R)) :=
  fun f ↦ mem_of_entries B.topologicalClosure B.isClosed_topologicalClosure hx f
    (fun k ↦ hc (entry k f))

end ScottishThirty.Disc
end
