module
public import LocalPerfectoid.Questions.Q20.PairDecay

/-! # Stability of simultaneous square and cube roots in every residue characteristic -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A]

private lemma nat_bound (n : ℕ) (x : A) : ‖(n : A) * x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le_max ..).trans (max_le ih le_rfl)

theorem cusp_distance (hA : IsPowMul (‖·‖ : A → ℝ)) {x y : A} {r : ℝ}
    (hr : r ≤ 1) (h₂ : ‖x ^ 2 - y ^ 2‖ ≤ r) (h₃ : ‖x ^ 3 - y ^ 3‖ ≤ r) : ‖x - y‖ ^ 4 ≤ r := by
  have h₀ := (norm_nonneg _).trans h₂
  have hb : ‖x - y‖ ^ 4 ≤ max (‖x - y‖ * r) r := by
    rw [← hA _ (by decide : 0 < 4),
      show (x - y) ^ 4 = (4 : ℕ) * ( (x - y) * (x ^ 3 - y ^ 3)) +
      -((3 : ℕ) * (x ^ 2 - y ^ 2) ^ 2) by norm_num; ring]
    apply (norm_add_le_max ..).trans
    rw [norm_neg]
    apply max_le_max
    · exact (nat_bound 4 _).trans ((norm_mul_le ..).trans
        (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)))
    · exact (nat_bound 3 _).trans ((norm_pow_le' _ (by decide : 0 < 2)).trans
        ((pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans
          (by rw [sq]; exact mul_le_of_le_one_right h₀ hr)))
  rcases le_total ‖x - y‖ 1 with h | h
  · exact hb.trans (max_le (mul_le_of_le_one_left h₀ h) le_rfl)
  have he : ‖x - y‖ ^ 4 ≤ ‖x - y‖ := hb.trans
    (max_le (mul_le_of_le_one_right (norm_nonneg _) hr) (hr.trans h))
  have he' : ‖x - y‖ ≤ 1 := by
    by_contra! hn
    exact he.not_gt (by simpa using pow_lt_pow_right₀ hn (by decide : 1 < 4))
  exact hb.trans (max_le (mul_le_of_le_one_left h₀ he') le_rfl)

theorem cusp_sub {x y z : A} {r : ℝ} (hx : ‖x - z‖ ≤ r) (hy : ‖y - z‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [← sub_sub_sub_cancel_right x y z, sub_eq_add_neg (x - z)]
  exact (norm_add_le_max ..).trans (max_le hx (by rwa [norm_neg]))

end ScottishTwenty.Shell
end
