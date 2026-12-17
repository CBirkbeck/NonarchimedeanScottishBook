module

public import LocalPerfectoid.Questions.Q02.Twist

/-!
# Inverting the triangular substitution without tilting

For a fixed root level the original inverse coordinate is a fixed point
modulo p of the map y ↦ W⁻¹ (1 - b y^p). The coefficient b is small
but there is no uniform bound below one as the root level varies.
We iterate separately at each level, then use the deep-root estimate.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry.Twist
open IsUltrametricDist

variable {D : Type*} [NormedCommRing D] [NormOneClass D] [IsUltrametricDist D]
  [NormMulClass D] {p : ℕ} (T : Twist p D) {R : Subring D}

theorem inverse_approx (hn : 0 < ‖(p : D)‖) (n : ℕ) (hb : T.b n ∈ R)
    (hV : (↑(T.W n)⁻¹ : D) ∈ R) :
    ∃ y ∈ R, ‖y - (↑(T.w n)⁻¹ : D)‖ ≤ ‖(p : D)‖ := by
  let u : D := ↑(T.w n)⁻¹
  let V : D := ↑(T.W n)⁻¹
  let F (y : D) := V * (1 - T.b n * y ^ p)
  have hu : ‖u‖ = 1 := unit_inv_norm (T.wn n)
  have hv : ‖V‖ = 1 := unit_inv_norm (T.Wn n)
  refine approx_fixed R F u hu.le (fun y hy ↦
    R.mul_mem hV (R.sub_mem R.one_mem (R.mul_mem hb (R.pow_mem hy _))))
    hn (norm_nonneg _) (T.bn n) ?_ ?_ ?_
  · have he : F u - u = V * ((1 - correction p T.w T.b n) - (T.W n : D) * u) := by
      dsimp only [F, correction]
      rw [mul_sub V _ ((T.W n : D) * u), ← mul_assoc V (T.W n : D),
        show V * (T.W n : D) = 1 from (T.W n).inv_mul, one_mul]
    rw [he, norm_mul, hv, one_mul, norm_sub_rev]
    exact T.err n
  · intro y hy
    rw [show F y - F u = V * (T.b n * (u ^ p - y ^ p)) by dsimp only [F]; ring,
      norm_mul, hv, one_mul, norm_mul, norm_sub_rev (u ^ p)]
    exact mul_le_mul_of_nonneg_left (integral_lipschitz hy hu.le _) (norm_nonneg _)
  · intro y hy
    dsimp only [F]
    rw [norm_mul, hv, one_mul, sub_eq_add_neg]
    apply (norm_add_le_max _ _).trans
    rw [norm_one, norm_neg, norm_mul, norm_pow]
    exact max_le le_rfl ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀
      (norm_nonneg _) hy)).trans (T.bn n).le)

theorem inverse_mem (hp : p.Prime) (hn : 0 < ‖(p : D)‖) (hs : ‖(p : D)‖ < 1)
    (hR : IsClosed (R : Set D)) (hb : ∀ n, T.b n ∈ R)
    (hV : ∀ n, (↑(T.W n)⁻¹ : D) ∈ R) (j : ℕ) :
    (↑(T.w j)⁻¹ : D) ∈ R := by
  apply tower_mem hp hs hR (x := fun n ↦ (↑(T.w n)⁻¹ : D)) _ _ _ j
  · intro n
    rw [← Units.val_pow_eq_pow_val, inv_pow, T.wp]
  · exact fun n ↦ (unit_inv_norm (T.wn n)).le
  · exact fun n ↦ T.inverse_approx hn n (hb n) (hV n)

omit [IsUltrametricDist D] [NormOneClass D] in
theorem forward_error (hp : 0 < p) (n : ℕ) :
    ‖(T.W n : D) + T.b n * (↑(T.w n)⁻¹ : D) ^ (p - 1) - (T.w n : D)‖ ≤ ‖(p : D)‖ := by
  have he : ((T.W n : D) * (↑(T.w n)⁻¹ : D) - (1 - correction p T.w T.b n)) *
      (T.w n : D) = (T.W n : D) + T.b n * (↑(T.w n)⁻¹ : D) ^ (p - 1) - (T.w n : D) := by
    have hpow : (↑(T.w n)⁻¹ : D) ^ p = (↑(T.w n)⁻¹ : D) ^ (p - 1) * (↑(T.w n)⁻¹ : D) := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [sub_mul, mul_assoc, Units.inv_mul, mul_one, sub_mul, one_mul,
      correction, hpow, mul_assoc, mul_assoc, Units.inv_mul, mul_one]
    ring
  rw [← he, norm_mul, T.wn, mul_one]
  exact T.err n

theorem forward_mem (hp : p.Prime) (hn : 0 < ‖(p : D)‖) (hs : ‖(p : D)‖ < 1)
    (hR : IsClosed (R : Set D)) (hb : ∀ n, T.b n ∈ R)
    (hW : ∀ n, (T.W n : D) ∈ R) (hV : ∀ n, (↑(T.W n)⁻¹ : D) ∈ R)
    (j : ℕ) : (T.w j : D) ∈ R := by
  apply tower_mem hp hs hR (x := fun n ↦ (T.w n : D)) _ _ _ j
  · intro n
    rw [← Units.val_pow_eq_pow_val, T.wp]
  · exact fun n ↦ (T.wn n).le
  · exact fun n ↦ ⟨_, R.add_mem (hW n) (R.mul_mem (hb n)
      (R.pow_mem (T.inverse_mem hp hn hs hR hb hV n) (p - 1))), T.forward_error hp.pos n⟩

end ScottishBook.Question02.Carry.Twist
end
