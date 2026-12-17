module

public import LocalPerfectoid.Questions.Q30.GraphStalk
public import LocalPerfectoid.Questions.Q30.ThirtyNextChart

/-! # Extending across a dense chart using bounded polynomial expansions -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Patching
open TauCeti TauCeti.Huber Topology Filter
variable {A B C : Type} [NormedCommRing A] [NormedCommRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [NonarchimedeanRing C]
    [T2Space C] [CompleteSpace C]

theorem extend_of_chart_bound (f : A →+* B) (hi : Function.Injective f) (hd : DenseRange f)
    (u : A) {K : ℝ} (hK : 0 < K)
    (hb : ∀ (x : A) (ε : ℝ), ‖f x‖ < ε → ∃ (N : ℕ) (a : ℕ → A),
      ∑ i ∈ Finset.range N, u ^ i * a i = x ∧ ∀ i, ‖a i‖ ≤ K * ε)
    (l : A →+* C) (hc : Continuous l) (hu : IsPowerBounded (l u)) :
    ∃ h : B →+* C, Continuous h ∧ h.comp f = l := by
  let e := RingEquiv.ofBijective f.rangeRestrict ⟨fun _ _ h ↦ hi (congrArg Subtype.val h),
    f.rangeRestrict_surjective⟩
  let g := l.comp e.symm.toRingHom
  have hg (x : A) : g (e x) = l x := by simp [g]
  have hcont : ContinuousAt g 0 := by
    rw [ContinuousAt, map_zero]
    intro U hU
    obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean U hU
    obtain ⟨W, hW, hw⟩ := Huber.isBounded_iff.mp (isPowerBounded_iff.mp hu) _
      (V.isOpen.mem_nhds V.zero_mem)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp
      (hc.continuousAt.preimage_mem_nhds (x := 0) (by simpa using hW : W ∈ 𝓝 (l 0)))
    obtain ⟨ε, hε, hε'⟩ := exists_between (div_pos hδ hK)
    apply Metric.mem_nhds_iff.mpr
    refine ⟨ε, hε, ?_⟩
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [Metric.mem_ball, dist_zero_right] at hy
    obtain ⟨N, a, hx, ha⟩ := hb x ε hy
    change g (e x) ∈ U
    rw [hg, ← hx, map_sum]
    apply hV
    apply V.sum_mem
    intro i _
    rw [map_mul, map_pow, mul_comm]
    apply hw
    refine Set.mul_mem_mul (show l (a i) ∈ W from hδ' ?_) (Set.mem_range_self i)
    rw [Metric.mem_ball, dist_zero_right]
    exact (ha _).trans_lt ((lt_div_iff₀' hK).mp hε')
  have hgc := uniformContinuous_of_continuousAt_zero g hcont
  have he : IsUniformInducing f.range.subtype := isUniformEmbedding_subtypeVal.isUniformInducing
  have hr : DenseRange f.range.subtype := by
    apply DenseRange.of_comp (g := e)
    exact hd
  refine ⟨IsDenseInducing.extendRingHom he hr hgc,
    IsDenseInducing.continuous_extendRingHom he hr hgc, RingHom.ext fun x ↦ ?_⟩
  exact (IsDenseInducing.extendRingHom_eq he hr hgc (e x)).trans (hg x)

end ScottishThirty.Patching
end
