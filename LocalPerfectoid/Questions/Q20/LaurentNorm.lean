module
public import LocalPerfectoid.Questions.Q20.ScaleContract
public import LocalPerfectoid.Questions.Q20.LaurentCut

/-! # From an integral Laurent splitting to an estimate in real norms -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber ScottishTwenty.Laurent

variable {B C E : Type} [NormedCommRing B] [NormedCommRing C] [NormedCommRing E]
    [IsTateRing B] [IsTateRing C] [IsTateRing E]

omit [IsTateRing E] in
/-- One power in the integral estimate and one power for rounding
a real norm up to the next integral scale. -/
theorem split_scaled (s : B →+* E) (t : C →+* E) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (u : Scale B c) (v : Scale C c) (w : Scale E c)
    (hs : s (u.u : B) = (w.u : E)) (ht : t (v.u : C) = (w.u : E))
    (hB : IsPowMul (‖·‖ : B → ℝ)) (hC : IsPowMul (‖·‖ : C → ℝ))
    (hE : IsPowMul (‖·‖ : E → ℝ))
    (h : ∀ z : E, IsPowerBounded z → (w.u : E) * z ∈ Laurent.image s t) (z : E) :
    ∃ x y, s x - t y = z ∧ ‖x‖ ≤ c⁻¹ ^ 2 * ‖z‖ ∧ ‖y‖ ≤ c⁻¹ ^ 2 * ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0, 0, by simp [hz], by simp [hz], by simp [hz]⟩
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hz) ((one_lt_inv₀ hc).mpr hc')
  let m := n + 1
  have hz' : ‖(↑(w.u ^ m) : E) * z‖ ≤ 1 := by
    rw [w.scale_mul hc hE, ← le_inv_mul_iff₀ (zpow_pos hc _), mul_one, ← inv_zpow]
    exact hn'.le
  obtain ⟨x, y, hx, hy, he⟩ := (image_mem s t).mp (h _ (IsPowerBounded.of_norm_le_one hz'))
  have hnm : c ^ (-(m + 1)) ≤ c⁻¹ ^ 2 * ‖z‖ := by
    rw [zpow_neg, ← inv_zpow, show m + 1 = n + 2 by
      omega, zpow_add₀ (inv_ne_zero hc.ne'), zpow_ofNat, mul_comm]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  refine ⟨(↑(u.u ^ (-(m + 1))) : B) * x, (↑(v.u ^ (-(m + 1))) : C) * y, ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, u.zpow_map w s hs, v.zpow_map w t ht, ← mul_sub, he,
      ← mul_assoc (w.u : E), ← Units.val_mul, show w.u * w.u ^ m = w.u ^ (m + 1) by
      rw [zpow_add w.u m 1, zpow_one, mul_comm], zpow_neg, Units.inv_mul_cancel_left]
  · rw [u.scale_mul hc hB]
    exact (mul_le_of_le_one_right (by positivity)
      (((u.pseudo hc').isPowerBounded_iff_norm_le_one hB).mp hx)).trans hnm
  · rw [v.scale_mul hc hC]
    exact (mul_le_of_le_one_right (by positivity)
      (((v.pseudo hc').isPowerBounded_iff_norm_le_one hC).mp hy)).trans hnm

end ScottishTwenty.Shell
end
