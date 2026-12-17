module
public import LocalPerfectoid.Questions.Q25.KummerDetect

/-! # The distance to a Kummer generator has a minimum -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable.Kummer

open Function Finset IsUltrametricDist Metric Filter Topology

variable {E L : Type} [NontriviallyNormedField E]
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra E L]
    (p : ℕ) [hp : Fact p.Prime]

local notation "ι" => algebraMap E L
local notation "P" => ‖(p : L)‖

theorem attain [CompleteSpace E] (HS : Solver E p) (z : L)
    (hz : ‖z‖ = 1) (hne : ∀ x : E, ι x ≠ z)
    (hzp : ∃ a : E, ι a = z ^ p) :
    ∃ x : E, ∀ y : E, ‖z - ι x‖ ≤ ‖z - ι y‖ := by
  let d := infDist z (Set.range ι)
  have hne' : (Set.range ι).Nonempty := Set.range_nonempty _
  have hd : 0 < d := by
    have his : Isometry ι := Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, ← map_sub, map_norm, dist_eq_norm]
    apply (infDist_pos_iff_notMem_closure hne').mp
    rw [his.isClosedEmbedding.isClosed_range.closure_eq]
    exact fun ⟨x, h⟩ ↦ hne x h
  have low : ∀ x : E, d ≤ ‖z - ι x‖ := fun x ↦ by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem (Set.mem_range_self _)
  have approx : ∀ R : ℝ, d < R → ∃ x : E, ‖z - ι x‖ < R := by
    intro R hR
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (infDist_lt_iff hne').mp hR
    exact ⟨x, by rwa [← dist_eq_norm]⟩
  by_contra h
  have far : ∀ x : E, d < ‖z - ι x‖ :=
    fun x ↦ lt_of_not_ge fun hx ↦ h ⟨x, fun y ↦ hx.trans (low y)⟩
  have hd' : d < 1 := by simpa only [map_zero, sub_zero, hz] using far 0
  have near (U : Set ℝ) (hU : U ∈ 𝓝 d) :
      ∃ (α : ℝ) (t : L) (r : E), d < α ∧ α < 1 ∧ α ∈ U ∧
        ‖t‖ = α ∧ ι r = (1 + t) ^ p - 1 ∧ (∀ a : E, d < ‖t - ι a‖) ∧
          ∀ R : ℝ, d < R → ∃ a : E, ‖t - ι a‖ < R := by
    obtain ⟨R, hR, hRU⟩ := (nhdsGT_basis d).mem_iff.mp
      (mem_nhdsWithin_of_mem_nhds (inter_mem hU (gt_mem_nhds hd')))
    obtain ⟨x, hx⟩ := approx R hR
    have hα := hRU ⟨far x, hx⟩
    have hα' : ‖z - ι x‖ < 1 := hα.2
    have hux := left_norm (hα'.trans_eq hz.symm)
    rw [hz] at hux
    have hxn : ι x ≠ 0 := norm_ne_zero_iff.mp (hux.trans_ne one_ne_zero)
    have hxn' : x ≠ 0 := fun h ↦ hxn (by rw [h, map_zero])
    let t := z / ι x - 1
    have distt (a : E) : ‖t - ι a‖ = ‖z - ι (x * (1 + a))‖ := by
      rw [← mul_one ‖t - ι a‖, ← hux, ← norm_mul, map_mul, map_add, map_one]
      congr 1
      dsimp [t]
      field_simp
      ring
    obtain ⟨v, hv⟩ := hzp
    refine ⟨_, t, v / x ^ p - 1, far x, hα', hα.1, ?_, ?_, fun a ↦ by rw [distt]; exact far _, ?_⟩
    · simpa only [map_zero, sub_zero, add_zero, mul_one] using distt 0
    · rw [map_sub, map_div₀, hv, map_pow, map_one, ← div_pow]
      simp only [t, add_sub_cancel]
    · intro R hR
      obtain ⟨y, hy⟩ := approx R hR
      refine ⟨y / x - 1, ?_⟩
      rwa [distt, add_sub_cancel, mul_div_cancel₀ _ hxn']
  have hpd : P ≤ d ^ (p - 1) := by
    by_contra! hf
    have hP : 0 < P := (pow_pos hd _).trans hf
    have hd₁ : d ^ p < P * d :=
      (show d ^ p = d ^ (p - 1) * d by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]).trans_lt
        (mul_lt_mul_of_pos_right hf hd)
    have hd₂ : P * d ^ 2 < P * d := mul_lt_mul_of_pos_left
      (by rw [sq]; exact mul_lt_of_lt_one_right hd hd') hP
    obtain ⟨α, t, r, hα, hα', ⟨ha, hb⟩, ht, hr, hl, _⟩ :=
      near {a | a ^ p < P * d ∧ P * a ^ 2 < P * d}
        (inter_mem ((show ContinuousAt (fun a : ℝ ↦ a ^ p) d by
          fun_prop).eventually_lt continuousAt_const hd₁)
          ((show ContinuousAt (fun a : ℝ ↦ P * a ^ 2) d by
            fun_prop).eventually_lt continuousAt_const hd₂))
    have hp0 := norm_ne_zero_iff.mp hP.ne'
    have herr := linear_error p (ht.le.trans hα'.le)
    rw [ht, ← hr] at herr
    have high := mul_lt_mul_of_pos_left (hl (r / (p : E))) hP
    rw [map_div₀, map_natCast, norm_sub_rev, ← norm_mul, mul_sub, mul_div_cancel₀ _ hp0] at high
    apply high.not_ge
    rw [show ι r - (p : L) * t = (ι r - (t ^ p + (p : L) * t)) + t ^ p by ring]
    apply (norm_add_le_max _ _).trans
    rw [norm_pow, ht]
    exact max_le (herr.trans (le_of_lt hb)) (le_of_lt ha)
  have hd₂ : P * d ^ 2 < d ^ p := by
    calc
      _ ≤ d ^ (p - 1) * d ^ 2 := mul_le_mul_of_nonneg_right hpd (sq_nonneg _)
      _ = d ^ p * d := by
        rw [← pow_add, ← pow_succ, show p - 1 + 2 = p + 1 by have := hp.out.pos; omega]
      _ < _ := mul_lt_of_lt_one_right (pow_pos hd _) hd'
  obtain ⟨α, t, r, hα, hα', ha, ht, hr, hl, hu⟩ :=
    near {a | P * a ^ 2 < d ^ p}
    ((show ContinuousAt (fun a : ℝ ↦ P * a ^ 2) d by fun_prop).eventually_lt
      continuousAt_const hd₂)
  obtain ⟨b, hb⟩ := detect p HS hd hα hα' hpd ha t ht r hr hu
  exact (hl b).not_ge hb

theorem witness [CompleteSpace E] (HS : Solver E p) (z : L)
    (hz : ‖z‖ = 1) (hne : ∀ x : E, ι x ≠ z)
    (hzp : ∃ a : E, ι a = z ^ p) (hnorm : ∀ x : L, ∃ a : E, ‖a‖ = ‖x‖) :
    ∃ w : L, ‖w‖ = 1 ∧ ∀ x : E, 1 ≤ ‖w - ι x‖ := by
  obtain ⟨x, hx⟩ := attain p HS z hz hne hzp
  obtain ⟨a, ha⟩ := hnorm (z - ι x)
  have hd : 0 < ‖z - ι x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne x).symm)
  have hau : ι a ≠ 0 := norm_ne_zero_iff.mp (by rw [map_norm, ha]; exact hd.ne')
  refine ⟨(z - ι x) / ι a, by rw [norm_div, map_norm, ha, div_self hd.ne'], fun y ↦ ?_⟩
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hau)
  rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hau, one_mul, map_norm, ha, sub_sub, ← map_mul,
    ← map_add]
  exact hx _

end ScottishTwentyFive.Eventual.Stable.Kummer
end
