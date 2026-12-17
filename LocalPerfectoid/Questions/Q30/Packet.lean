module

public import LocalPerfectoid.Questions.Q30.Locus
public import LocalPerfectoid.Questions.Q30.Derivative

/-! # Normalizing a null family at an irrational Gauss point

Choose a maximal coefficient at the point, divide every coefficient by
the same Laurent monomial, and keep every tie. The reduction is a nonzero
polynomial with constant coefficients on a whole closed neighbourhood.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus

open Filter Topology Set

variable {k ι : Type} [Field k] {l r s : ℝ}

/-- At an irrational Gauss point every element of the unit ball reduces to a constant. -/
theorem reduces_to_constant (hs : Irrational s) {y : R k s s} (hy : ‖y‖ ≤ 1) :
    ∃ a : k, ‖y - c s s a‖ < 1 := by
  rcases hy.lt_or_eq with h | h
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  obtain ⟨i, a, ha, he, hl⟩ := leading hs (show y ≠ 0 by intro hz; simp [hz] at h)
  have hi : i = 0 := unique hs (by rw [← he, h]; simp [W, wt])
  exact ⟨a, by subst i; exact hl.trans_eq h⟩

theorem greatest_at (hl : l ≤ s) (hr : s ≤ r) (x : ι → R k l r)
    (hx : Tendsto x cofinite (𝓝 0)) (hne : ∃ i, x i ≠ 0) :
    ∃ i, ev hl hr (x i) ≠ 0 ∧ ∀ j, ‖ev hl hr (x j)‖ ≤ ‖ev hl hr (x i)‖ := by
  classical
  obtain ⟨i, hi⟩ := hne
  have hi' := (map_ne_zero_iff _ (ev_inj hl hr)).mpr hi
  have ht := Metric.tendsto_nhds.mp hx _ (norm_pos_iff.mpr hi')
  simp only [dist_zero_right] at ht
  let S := (eventually_cofinite.mp ht).toFinset
  have his : i ∈ S := (Set.Finite.mem_toFinset _).mpr (not_lt.mpr (ev_le hl hr _))
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image S (fun j ↦ ‖ev hl hr (x j)‖) ⟨i, his⟩
  refine ⟨j, norm_pos_iff.mp ((norm_pos_iff.mpr hi').trans_le (hj i his)), fun z ↦ ?_⟩
  by_cases hz : z ∈ S
  · exact hj _ hz
  have hz' : ‖x z‖ < ‖ev hl hr (x i)‖ := not_not.mp
    (fun h ↦ hz ((Set.Finite.mem_toFinset _).mpr h))
  exact (ev_le hl hr _).trans (hz'.le.trans (hj i his))

/-- A single neighbourhood works for every coefficient in the null family. -/
theorem normalize_family (hl : l ≤ s) (hr : s ≤ r) (hs : Irrational s) (x : ι → R k l r)
    (hx : Tendsto x cofinite (𝓝 0)) (hne : ∃ i, x i ≠ 0) :
    ∃ (m : Exp) (a : ι → k) (d e : ℝ), s ∈ Ioo d e ∧ (∃ i, a i ≠ 0) ∧
      ∀ {u v : ℝ} (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r),
        Icc u v ⊆ Ioo d e → ∀ j,
          ‖term m 1 * res hu huv hv (x j) - c u v (a j)‖ < 1 := by
  obtain ⟨i, hi, hmax⟩ := greatest_at hl hr x hx hne
  obtain ⟨m, w, hw, he, _⟩ := leading hs hi
  let y (j : ι) := term (-m) 1 * x j
  have yh : Tendsto y cofinite (𝓝 0) := by simpa [y] using hx.const_mul (term (-m) 1)
  have hn : ‖ev hl hr (y i)‖ = 1 := by
    unfold y
    rw [map_mul, ev_term, norm_product hs, he, norm_term _ one_ne_zero]
    simp only [W, max_self, ← wt_add, neg_add_cancel]
    simp [wt]
  have hb (j : ι) : ‖ev hl hr (y j)‖ ≤ 1 := by
    rw [← hn]
    unfold y
    rw [map_mul, map_mul, norm_product hs, norm_product hs]
    exact mul_le_mul_of_nonneg_left (hmax j) (norm_nonneg _)
  choose a ha using fun j ↦ reduces_to_constant hs (hb j)
  have hai : a i ≠ 0 := by
    intro e
    have hi' := ha i
    rw [e, map_zero, sub_zero, hn] at hi'
    exact (lt_irrefl _ hi')
  let z (j : ι) := y j - c l r (a j)
  have hz (j : ι) : ‖ev hl hr (z j)‖ < 1 := by
    unfold z
    rw [map_sub, show ev hl hr (c l r (a j)) = c s s (a j) from ev_term hl hr 0 _]
    exact ha j
  have ht : ∀ᶠ j in cofinite, ‖z j‖ < 1 := by
    filter_upwards [Metric.tendsto_nhds.mp yh 1 one_pos] with j hj
    rw [dist_zero_right] at hj
    have hzero : a j = 0 := by
      by_contra hj'
      have hc := (IsUltrametricDist.norm_add_le_max (ev hl hr (y j))
        (-(ev hl hr (y j) - c s s (a j)))).trans_lt (max_lt ((ev_le hl hr _).trans_lt hj)
          (by rw [norm_neg]; exact ha j))
      rw [← sub_eq_add_neg, sub_sub_cancel, const_norm hj'] at hc
      exact (lt_irrefl _ hc)
    simpa only [z, hzero, map_zero, sub_zero] using hj
  choose d e hde he' using fun j ↦ norm_lt_near hl hr (z j) (hz j)
  have hn' : ∀ᶠ t in 𝓝 s, ∀ j ∈ {j | ¬ ‖z j‖ < 1}, t ∈ Ioo (d j) (e j) :=
    (eventually_all_finite (eventually_cofinite.mp ht)).mpr
      (fun j _ ↦ Ioo_mem_nhds (hde j).1 (hde j).2)
  obtain ⟨d', e', hs', huv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn'
  refine ⟨-m, a, d', e', hs', ⟨i, hai⟩, ?_⟩
  intro u v hu h hv hsub j
  have hlt : ‖res hu h hv (z j)‖ < 1 := by
    by_cases hj : ‖z j‖ < 1
    · exact (res_le hu h hv _).trans_lt hj
    exact he' j hu h hv (fun _ ht ↦ huv (hsub ht) j hj)
  unfold z y at hlt
  rw [map_sub, map_mul, res_term, show res hu h hv (c l r (a j)) = c u v (a j) from
    res_term hu h hv 0 _] at hlt
  exact hlt

end ScottishThirty.Annulus
end
