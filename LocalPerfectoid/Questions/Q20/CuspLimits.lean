module
public import LocalPerfectoid.Questions.Q20.CuspDistance

/-! # Error estimates for the adjusted roots -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A]

theorem cusp_power_error (hA : IsPowMul (‖·‖ : A → ℝ)) {x y b : A} {r K : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hK : 1 ≤ K) (hy : ‖y‖ ≤ 1) (hx : ‖x - y‖ ≤ K * r)
    (k : ℕ) (he : ‖y ^ k - b‖ ≤ r) : ‖x ^ k - b‖ ≤ K ^ (k + 1) * r := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hu : ‖x‖ ≤ K := by
    rw [← sub_add_cancel x y]
    exact (norm_add_le_max ..).trans
      (max_le (hx.trans (mul_le_of_le_one_right hk.le hr')) (hy.trans hK))
  have hp (n : ℕ) : ‖x ^ n‖ ≤ K ^ n := by
    cases n with
    | zero => rw [pow_zero, pow_zero]; exact Scale.norm_one_le hA
    | succ n => exact (hA x (Nat.succ_pos n)).le.trans (pow_le_pow_left₀ (norm_nonneg _) hu _)
  have hb (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ K ^ (n + 1) * r := by
    induction n with
    | zero => simp only [pow_zero, sub_self, norm_zero]; positivity
    | succ n ih =>
      rw [show x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y by ring]
      refine (norm_add_le_max ..).trans (max_le ?_ ?_)
      · refine (norm_mul_le ..).trans
          ((mul_le_mul (hp n) hx (norm_nonneg _) (by positivity)).trans ?_)
        rw [← mul_assoc, ← pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) hr
      · exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans
          (ih.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) hr)))
  rw [← sub_add_sub_cancel (x ^ k) (y ^ k) b]
  exact (norm_add_le_max ..).trans (max_le (hb k)
    (he.trans (le_mul_of_one_le_left hr (one_le_pow₀ hK))))

theorem cusp_limit {E : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, IsUltrametricDist (E i)]
    (hE : ∀ i, IsPowMul (‖·‖ : E i → ℝ)) (x y : ∀ i, E i)
    (h₂ : Tendsto (fun i ↦ ‖x i ^ 2 - y i ^ 2‖) atTop (𝓝 0))
    (h₃ : Tendsto (fun i ↦ ‖x i ^ 3 - y i ^ 3‖) atTop (𝓝 0)) :
    Tendsto (fun i ↦ ‖x i - y i‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := h₂.max h₃
  rw [max_self] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds (pow_pos hε 4))] with i hi hi'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  apply (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by decide : 4 ≠ 0)).mp
  exact (cusp_distance (hE i) hi.le (le_max_left ..) (le_max_right ..)).trans_lt hi'

end ScottishTwenty.Shell
end
