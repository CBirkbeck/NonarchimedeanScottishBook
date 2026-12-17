module

public import LocalPerfectoid.Questions.Q15.IntegerIdeals

/-! # Recovering spherical completeness from the bounded ideal condition -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open TauCeti Metric UniformSpace
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- A bounded chain of balls has a common point in the field itself. -/
theorem bounded_balls_of_ideals (hK : ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r)
    (h : BoundedIdeals (Valued.integer K)) (a : ℕ → K) (r : ℕ → ℝ)
    (hr : Antitone r) (ha : ∀ i j, i ≤ j → dist (a j) (a i) ≤ r i)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ i, δ ≤ r i) :
    ∃ x : K, ∀ i, dist x (a i) ≤ r i := by
  have h0 := hδ.trans_le (hb 0)
  obtain ⟨u, hu⟩ := hK (r 0) h0
  have hu0 : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ h0)
  have realize (s : ℝ) (hs : 0 < s) (hle : s ≤ r 0) :
      ∃ b : Valued.integer K, ‖(b : K)‖ = s / r 0 := by
    obtain ⟨b, hb⟩ := hK _ (div_pos hs h0)
    exact ⟨⟨b, Valued.integer.mem_iff_norm_le_one.mpr (hb.trans_le
      ((div_le_one h0).mpr hle))⟩, hb⟩
  choose b he using fun i ↦ realize (r i) (hδ.trans_le (hb i)) (hr (Nat.zero_le _))
  obtain ⟨d, hd⟩ := realize δ hδ (hb 0)
  have hd0 : d ≠ 0 := by
    have hpos := norm_pos_iff.mp (show 0 < ‖(d : K)‖ from (div_pos hδ h0).trans_eq hd.symm)
    exact fun h ↦ hpos (congrArg Subtype.val h)
  let L := fun i ↦ Ideal.span {b i}
  have hm (i) (x : Valued.integer K) : x ∈ L i ↔ ‖(x : K)‖ ≤ r i / r 0 := by
    unfold L
    rw [Ideal.mem_span_singleton,
      Valued.integer.dvd_iff_norm_le, he]
  have hl : Antitone L := fun i j hij x hx ↦
    (hm i x).mpr (((hm j x).mp hx).trans (div_le_div_of_nonneg_right (hr hij) h0.le))
  have hlow (i) (x : Valued.integer K) (_hx : x ∈ L 0) : d * x ∈ L i := by
    apply (hm i _).mpr
    change ‖(d : K) * (x : K)‖ ≤ _
    rw [norm_mul, hd]
    exact (mul_le_of_le_one_right (div_pos hδ h0).le
      (Valued.integer.mem_iff_norm_le_one.mp x.property)).trans
      (div_le_div_of_nonneg_right (hb i) h0.le)
  let c : ℕ → Valued.integer K := fun i ↦ ⟨(a i - a 0) / u,
    Valued.integer.mem_iff_norm_le_one.mpr (by
      rw [norm_div, hu, div_le_one h0, ← dist_eq_norm]
      exact ha _ _ (Nat.zero_le _))⟩
  obtain ⟨z, hz⟩ := (h L hl (fun i ↦ Submodule.fg_span_singleton _) d hd0 hlow).2 c (by
    intro i j hij
    apply (hm i _).mpr
    change ‖(a j - a 0) / u - (a i - a 0) / u‖ ≤ _
    rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hu, ← dist_eq_norm]
    exact div_le_div_of_nonneg_right (ha i j hij) h0.le)
  refine ⟨(z : K) * u + a 0, fun i ↦ ?_⟩
  have hsub : (z : K) * u + a 0 - a i = ((z : K) - (c i : K)) * u := by
    change _ = ((z : K) - (a i - a 0) / u) * u
    rw [sub_mul, div_mul_cancel₀ _ hu0, sub_sub_eq_add_sub]
  rw [dist_eq_norm, hsub, norm_mul, hu]
  exact (le_div_iff₀ h0).mp ((hm i _).mp (hz i))

/-- The positive lower bound is exactly what is needed to move all centres
to the dense subfield at a single accuracy. In the other case the centres
already form a Cauchy sequence in the completion. -/
theorem sphericallyComplete_completion_of_boundedIdeals
    (hK : ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r)
    (h : BoundedIdeals (Valued.integer K)) :
    SphericallyCompleteSpace (Completion K) := by
  refine ⟨fun {c r} hr hl ↦ ?_⟩
  by_cases hex : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ r i
  · obtain ⟨δ, hδ, hb⟩ := hex
    choose a ha using fun i ↦ Metric.denseRange_iff.mp Completion.denseRange_coe (c i) δ hδ
    have hball (i) : closedBall (c i) (r i) = closedBall (a i : Completion K) (r i) :=
      IsUltrametricDist.closedBall_eq_of_mem
        (show (a i : Completion K) ∈ closedBall (c i) (r i) from
          (dist_comm _ _).trans_le ((ha i).le.trans (hb i)))
    have hd (i j : ℕ) (hij : i ≤ j) : dist (a j) (a i) ≤ r i := by
      have hc : (a j : Completion K) ∈ closedBall (c j) (r j) := by
        rw [hball]; exact mem_closedBall_self (hr j)
      have ht : (a j : Completion K) ∈ closedBall (c i) (r i) := hl hij hc
      rwa [hball, mem_closedBall, Completion.dist_eq] at ht
    have hanti : Antitone r := by
      intro i j hij
      obtain ⟨t, ht⟩ := hK _ (hδ.trans_le (hb j))
      have hy : ((a j + t : K) : Completion K) ∈ closedBall (c j) (r j) := by
        rw [hball, mem_closedBall, Completion.dist_eq, dist_eq_norm, add_sub_cancel_left, ht]
      have hy' : ((a j + t : K) : Completion K) ∈ closedBall (c i) (r i) := hl hij hy
      rw [hball, mem_closedBall, Completion.dist_eq] at hy'
      have he := (IsUltrametricDist.dist_triangle_max (a j + t) (a i) (a j)).trans
        (max_le hy' ((dist_comm _ _).trans_le (hd i j hij)))
      rwa [dist_eq_norm, add_sub_cancel_left, ht] at he
    obtain ⟨x, hx⟩ := bounded_balls_of_ideals hK h a r hanti hd hδ hb
    refine ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [hball, mem_closedBall, Completion.dist_eq]
    exact hx i
  · push Not at hex
    have hc : CauchySeq c := Metric.cauchySeq_iff'.mpr fun ε hε ↦ by
      obtain ⟨i, hi⟩ := hex ε hε
      exact ⟨i, fun j hij ↦ lt_of_le_of_lt
        (show dist (c j) (c i) ≤ r i from hl hij (mem_closedBall_self (hr j))) hi⟩
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
    exact isClosed_closedBall.mem_of_tendsto hx
      (Filter.eventually_atTop.mpr ⟨i, fun j hij ↦ hl hij (mem_closedBall_self (hr j))⟩)

theorem boundedIdeals_integer_iff (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (hK : ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) :
    BoundedIdeals (Valued.integer K) ↔ SphericallyCompleteSpace (Completion K) :=
  ⟨sphericallyComplete_completion_of_boundedIdeals hK, fun _ ↦ boundedIdeals_integer K hK⟩

end ScottishFifteen
end
