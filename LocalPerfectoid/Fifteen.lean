module
public import LocalPerfectoid.FifteenColon
public import LocalPerfectoid.FifteenCut
public import LocalPerfectoid.FifteenGauss

/-!
# Problem 15. A missing real value obstructs coherence of the Witt ring

This proves the rank-one negative case of Kedlaya, "Some ring-theoretic
properties of Ainf", Theorem 1.2. Gauss valuations at radii tending to one
replace the Newton polygon calculation. We exhibit a specific non-finitely
generated ideal quotient.
-/

@[expose] public section
namespace ScottishFifteen
open WittVector Filter Topology
open scoped NNReal

variable {K O : Type*} [Field K] [CommRing O] [Algebra O K] [IsDomain O] [ValuationRing O]
    {v : Valuation K ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP O p] [PerfectRing O p]

/-- A missing cut in the value group gives a colon ideal which cannot be
finitely generated. -/
theorem missing_cut (hv : v.Integers O) (hf : ¬IsField O) {r : ℝ≥0}
    (hr : 0 < r) (ht : r ≤ 1) (hmiss : r ∉ Set.range v) :
    ∃ (a : O) (b : WittVector p O), ¬ (colon (teichmuller p a) b).FG := by
  obtain ⟨a,ha,ha'⟩ := dense_values p hv hf hr ht
  obtain ⟨x,hx,hlim⟩ := sequence_below p hv hf hr ht
  obtain ⟨b,hb⟩ := exists_expansion p x
  refine ⟨a,b,?_⟩
  intro hfg
  let f : WittVector p O →+* O := constantCoeff
  obtain ⟨u,hu,he⟩ := exists_map_eq_span_of_fg hfg f
  let V := v (algebraMap O K (f u))
  let A := v (algebraMap O K a)
  have hle : r * V ≤ A := by
    refine le_of_tendsto (hlim.mul (tendsto_const_nhds (x := V))) <|
      Eventually.of_forall fun n ↦ ?_
    have h := coeff_bound hv (mem_colon.mp hu) n
    rw [hb] at h
    exact h
  have hlt : V < A / r := by
    rw [lt_div_iff₀ hr,mul_comm]
    apply lt_of_le_of_ne hle
    intro heq
    have hV : V ≠ 0 := by
      intro h
      exact ha.ne' (heq.symm.trans (by rw [h,mul_zero]))
    apply hmiss
    refine ⟨algebraMap O K a / algebraMap O K (f u),?_⟩
    rw [map_div₀]
    exact (div_eq_iff hV).mpr heq.symm
  obtain ⟨t,hu',ht'⟩ := dense_values p hv hf hlt (div_lt_one hr |>.mpr ha').le
  have hmem : teichmuller p t ∈ colon (teichmuller p a) b := by
    apply mem_colon.mpr
    apply teich_dvd hv
    intro n
    rw [hb]
    exact (mul_le_mul' (hx n).le le_rfl).trans ((lt_div_iff₀' hr).mp ht').le
  have hdiv : f u ∣ f (teichmuller p t) := by
    apply Ideal.mem_span_singleton.mp
    rw [← he]
    exact Ideal.mem_map_of_mem f hmem
  rw [show f (teichmuller p t) = t from teichmuller_coeff_zero p t] at hdiv
  exact hu'.not_ge (hv.le_of_dvd hdiv)

/-- For any nonfield perfect valuation ring of characteristic p with
a real-valued valuation, coherence forces the full real value group. -/
theorem problem15_rank_one (hv : v.Integers O) (hf : ¬IsField O)
    (hn : ¬ Function.Surjective v) : ¬ TauCeti.IsCoherentRing (WittVector p O) := by
  intro h
  apply hn
  have small {r : ℝ≥0} (hr : 0 < r) (ht : r ≤ 1) : r ∈ Set.range v := by
    by_contra hmiss
    obtain ⟨a,b,hbad⟩ := missing_cut p hv hf hr ht hmiss
    exact hbad (fg_colon _ _)
  intro r
  rcases eq_or_ne r 0 with h0|h0
  · exact ⟨0, by rw [h0,map_zero]⟩
  have hr := lt_of_le_of_ne zero_le (Ne.symm h0)
  rcases le_total r 1 with h|h
  · exact small hr h
  obtain ⟨x,hx⟩ := small (inv_pos.mpr hr) (inv_le_one_of_one_le₀ h)
  exact ⟨x⁻¹,by rw [map_inv₀,hx,inv_inv]⟩

end ScottishFifteen
