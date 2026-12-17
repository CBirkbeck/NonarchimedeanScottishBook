module
public import LocalPerfectoid.Questions.Q20.SquareCut

/-! # A bounded Bézout identity on one normalized perfectoid ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid IsUltrametricDist

variable {A : Type} [NormedCommRing A] [CompleteSpace A] [IsTateRing A]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (u : Scale A c) (ha : IsPowMul (‖·‖ : A → ℝ))
    (n : ℕ) (y z : A) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) → v (u.u : A) = c → c ^ n < max (v y) (v z))

private lemma small_square {B : Type} [NormedCommRing B] {y x : B} (hy : ‖y‖ ≤ 1) :
    ‖y ^ 2 * x‖ ≤ ‖x‖ := by
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact (norm_pow_le' _ (by decide : 0 < 2)).trans (pow_le_one₀ (norm_nonneg _) hy)

include p ha hc hc' hy hz h in
/-- Start with the two division solutions. Their difference on the
overlap is a single multiple of the Koszul relation, so only one
controlled Laurent splitting is necessary. -/
theorem shell_bezout (x : A) :
    ∃ a b : A, y ^ 2 * a + z ^ 2 * b = x ∧ max ‖a‖ ‖b‖ ≤ c⁻¹ ^ (4 * n + 2) * ‖x‖ := by
  obtain ⟨B, C, E, _, _, _, _, _, l, r, s, t, g, k, H, hg, hk, hg', hk', hn, hs, ht, hdiff⟩ :=
    square_cut p hc hc' u ha n y z h
  let M := s g * t k * s (l x)
  obtain ⟨G, K, hGK, hG, hK⟩ := hdiff M
  have hm₁ : s (l z) ^ 2 * M = t k * t (r x) := by
    have hv : s (l z) ^ 2 * s g = 1 := by rw [← map_pow, ← map_mul, hg, map_one]
    dsimp only [M]
    rw [← mul_assoc, ← mul_assoc, hv, one_mul, H.comm]
  have hm₂ : t (r y) ^ 2 * M = s g * s (l x) := by
    have hv : t (r y) ^ 2 * t k = 1 := by rw [← map_pow, ← map_mul, hk, map_one]
    dsimp only [M]
    rw [mul_comm (s g) (t k), ← mul_assoc, ← mul_assoc, hv,
      one_mul]
  have ha' : s (l z ^ 2 * G) = t (k * r x + r z ^ 2 * K) := by
    rw [map_add, map_mul, map_mul, map_mul, map_pow, map_pow, ← H.comm z, ← hm₁, ← hGK]
    ring
  have hb' : s (g * l x - l y ^ 2 * G) = t (-(r y ^ 2 * K)) := by
    rw [map_sub, map_neg, map_mul, map_mul, map_mul, map_pow, map_pow, H.comm y, ← hm₂, ← hGK]
    ring
  obtain ⟨a, ha₁, ha₂⟩ := H.glue _ _ ha'
  obtain ⟨b, hb₁, hb₂⟩ := H.glue _ _ hb'
  refine ⟨a, b, H.sep _ _ ?_ ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, ha₁, hb₁]
    linear_combination l x * hg
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, ha₂, hb₂]
    linear_combination r x * hk
  have hl (d : A) : ‖l d‖ ≤ ‖d‖ := (le_max_left _ _).trans (hn d).ge
  have hr (d : A) : ‖r d‖ ≤ ‖d‖ := (le_max_right _ _).trans (hn d).ge
  have hM : ‖M‖ ≤ c⁻¹ ^ (4 * n) * ‖x‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ((hs _).trans (hl _)) (norm_nonneg _)
      (by positivity))
    rw [show 4 * n = 2 * n + 2 * n by omega, pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul ((hs _).trans hg') ((ht _).trans hk')
      (norm_nonneg _) (by positivity))
  let R := c⁻¹ ^ (4 * n + 2) * ‖x‖
  have hR : c⁻¹ ^ 2 * ‖M‖ ≤ R := by
    dsimp [R]
    rw [pow_add, mul_comm _ (c⁻¹ ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hD : c⁻¹ ^ (2 * n) ≤ c⁻¹ ^ (4 * n + 2) :=
    pow_le_pow_right₀ ((one_lt_inv₀ hc).mpr hc').le (by omega)
  have h₁ : ‖g * l x‖ ≤ R :=
    (norm_mul_le _ _).trans (mul_le_mul (hg'.trans hD) (hl x) (norm_nonneg _) (by positivity))
  have h₂ : ‖k * r x‖ ≤ R :=
    (norm_mul_le _ _).trans (mul_le_mul (hk'.trans hD) (hr x) (norm_nonneg _) (by positivity))
  have h₃ (d : A) (hd : ‖d‖ ≤ 1) : ‖l d ^ 2 * G‖ ≤ R :=
    (small_square ((hl d).trans hd)).trans (hG.trans hR)
  have h₄ (d : A) (hd : ‖d‖ ≤ 1) : ‖r d ^ 2 * K‖ ≤ R :=
    (small_square ((hr d).trans hd)).trans (hK.trans hR)
  rw [hn a, hn b, ha₁, ha₂, hb₁, hb₂, norm_neg]
  exact max_le (max_le (h₃ z hz) ((norm_add_le_max _ _).trans (max_le h₂ (h₄ z hz))))
    (max_le ((ultrametric_sub _ _).trans (max_le h₁ (h₃ y hy))) (h₄ y hy))

end ScottishTwenty.Shell
end
