module
public import LocalPerfectoid.Questions.Q20.CriticalTame

/-! # Recovering the vanishing order from a derivative over a ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial

variable {S I : Type} [CommRing S] {F : S[X]}

lemma of_derivative {n : ℕ} {a : S}
    (hd : (X - C a) ^ n ∣ F.derivative)
    (hr : ∀ k : ℕ, 0 < k → k ≤ n → IsRegular (k : S)) :
    (X - C a) ^ (n + 1) ∣ F - C (F.eval a) := by
  induction n with
  | zero => rw [zero_add, pow_one]; exact X_sub_C_dvd_sub_C_eval
  | succ n ih =>
    let b := X - C a
    obtain ⟨U, hU⟩ := ih ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) (fun k hk hl ↦
      hr k hk (hl.trans (Nat.le_succ n)))
    obtain ⟨V, hV⟩ := hd
    have he := congrArg derivative hU
    rw [map_sub, derivative_C, sub_zero, hV, derivative_mul, derivative_X_sub_C_pow,
      Nat.add_sub_cancel, pow_succ] at he
    have hl : b * V = C (↑(n + 1 : ℕ) : S) * U + b * U.derivative := by
      apply ((monic_X_sub_C a).pow n).isRegular.1
      change b ^ n * b * V = C (↑(n + 1 : ℕ) : S) * b ^ n * U + b ^ n * b * U.derivative at he
      change b ^ n * _ = b ^ n * _
      linear_combination he
    have hh := congrArg (eval a) hl
    simp only [b, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hh
    have hu : b ∣ U := dvd_iff_isRoot.mpr ((hr _ n.succ_pos le_rfl).1
      (hh.symm.trans (mul_zero _).symm))
    rw [hU, pow_succ _ (n + 1)]
    exact mul_dvd_mul (dvd_refl _) hu

lemma orders [Fintype I] {a : I → S} {n : I → ℕ} {c : S}
    (hd : F.derivative = C c * ∏ i, (X - C (a i)) ^ n i)
    (hr : ∀ i (k : ℕ), 0 < k → k ≤ n i → IsRegular (k : S)) (i : I) :
    (X - C (a i)) ^ (n i + 1) ∣ F - C (F.eval (a i)) := by
  apply of_derivative _ (hr i)
  rw [hd]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _

end ScottishTwenty.Critical
end
