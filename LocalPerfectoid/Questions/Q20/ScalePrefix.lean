module
public import LocalPerfectoid.Questions.Q20.ShellRadii

/-! # Scaling integral splittings for a whole finite prefix -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct Solvable SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology
  UniformSpace Polynomial

variable {H J : ℕ → Type} [∀ i, NormedCommRing (H i)] [∀ i, NormedCommRing (J i)]
    (l : ∀ i, H i →+* J i) (r : ∀ i, H (i + 1) →+* J i)
    {c : ℝ} (w : ∀ i, Scale (H i) c) (u : ∀ i, Scale (J i) c)
    (hc : 0 < c) (hc' : c < 1)
    (hn : ∀ i, IsPowMul (‖·‖ : H i → ℝ)) (hj : ∀ i, IsPowMul (‖·‖ : J i → ℝ))
    (hl : ∀ i, l i ((w i).u : H i) = ((u i).u : J i))
    (hr : ∀ i, r i ((w (i + 1)).u : H (i + 1)) = ((u i).u : J i))

include hc hc' hn hj hl hr in
theorem scale_prefix (i : ℕ)
    (h : ∀ z : J i, IsPowerBounded z → ∃ x : ∀ j, H j, (∀ j, IsPowerBounded (x j)) ∧
      (∀ j, i + 1 < j → x j = 0) ∧ (∀ j, j < i → adj l r x j = 0) ∧
      adj l r x i = ((u i).u : J i) * z)
    (z : J i) :
    ∃ x : ∀ j, H j, (∀ j, ‖x j‖ ≤ (c ^ 3)⁻¹ * ‖z‖) ∧
      (∀ j, i + 1 < j → x j = 0) ∧ (∀ j, j < i → adj l r x j = 0) ∧ adj l r x i = z := by
  by_cases hz : z = 0
  · subst z
    refine ⟨fun _ ↦ 0, fun _ ↦ by simp, fun _ _ ↦ rfl, fun j _ ↦ ?_, ?_⟩
    · change l j 0 - r j 0 = 0
      simp
    · change l i 0 - r i 0 = 0
      simp
  obtain ⟨n, hn₀, hn'⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hz) ((one_lt_inv₀ hc).mpr hc')
  let m := n + 1
  have hz' : ‖(↑((u i).u ^ m) : J i) * z‖ ≤ 1 := by
    rw [(u i).scale_mul hc (hj i), ← le_inv_mul_iff₀ (zpow_pos hc _), mul_one, ← inv_zpow]
    exact hn'.le
  obtain ⟨x, hx, hx₀, hx₁, hx₂⟩ := h _ (IsPowerBounded.of_norm_le_one hz')
  have hnm : c ^ (-(m + 1)) ≤ (c ^ 3)⁻¹ * ‖z‖ := by
    rw [zpow_neg, ← inv_zpow, show m + 1 = n + 2 by
      omega, zpow_add₀ (inv_ne_zero hc.ne'), zpow_ofNat,
      mul_comm, inv_pow]
    refine mul_le_mul ?_ hn₀ (by positivity) (by positivity)
    rw [← one_div, ← one_div (c ^ 3)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hc.le hc'.le (by decide))
  let y (j) := (↑((w j).u ^ (-(m + 1))) : H j) * x j
  have he (j) : adj l r y j = (↑((u j).u ^ (-(m + 1))) : J j) * adj l r x j := by
    change l j (y j) - r j (y (j + 1)) = _ * (l j (x j) - r j (x (j + 1)))
    unfold y
    rw [map_mul, map_mul, (w j).zpow_map _ _ (hl j), (w (j + 1)).zpow_map _ _ (hr j), mul_sub]
  refine ⟨y, ?_, fun j hj' ↦ by simp [y, hx₀ j hj'], ?_, ?_⟩
  · intro j
    unfold y
    rw [(w j).scale_mul hc (hn j)]
    exact (mul_le_of_le_one_right (by positivity)
      ((((w j).pseudo hc').isPowerBounded_iff_norm_le_one (hn j)).mp (hx j))).trans hnm
  · intro j hji
    rw [he, hx₁ j hji, mul_zero]
  rw [he, hx₂, ← mul_assoc ((u i).u : J i), ← Units.val_mul,
    show (u i).u * (u i).u ^ m = (u i).u ^ (m + 1) by rw [zpow_add (u i).u m 1, zpow_one, mul_comm],
    zpow_neg, Units.inv_mul_cancel_left]

end ScottishTwenty.Shell
end
