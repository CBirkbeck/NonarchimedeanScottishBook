module
public import LocalPerfectoid.Questions.Q20.ScaleCut

/-! # Approximating a simultaneous square and cube root on a small-defect shell

Apply one normalized Laurent cut to the square coordinate. The candidate
is zero on the small side and the quotient on the large side. A bounded
difference splitting glues these local approximations.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid IsUltrametricDist

private lemma square_change {R : Type} [NormedCommRing R] [IsUltrametricDist R]
    {x y a : R} {r D : ℝ} (hr : r ≤ 1) (hD : 1 ≤ D)
    (hx : ‖x‖ ≤ D) (hh : ‖x - y‖ ≤ r) (he : ‖y ^ 2 - a‖ ≤ r) : ‖x ^ 2 - a‖ ≤ r * D := by
  have hy : ‖y‖ ≤ D := by
    have h := (ultrametric_sub x (x - y)).trans (max_le hx (hh.trans (hr.trans hD)))
    rwa [sub_sub_cancel] at h
  rw [show x ^ 2 - a = (x - y) * (x + y) + (y ^ 2 - a) by ring]
  refine (norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans ?_) ?_)
  · exact mul_le_mul hh ((norm_add_le_max _ _).trans (max_le hx hy))
      (norm_nonneg _) ((norm_nonneg _).trans hh)
  exact he.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hh) hD)

private lemma inv_shift {c : ℝ} (hc : 0 < c) (hc' : c < 1) {m n k : ℕ}
    (h : m + k ≤ n) : c⁻¹ ^ m * c ^ n ≤ c ^ k := by
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos hc _), ← pow_add]
  exact pow_le_pow_of_le_one hc.le hc'.le h

/-- The exponent 36 leaves room for the cost of splitting at every
positive index. At index zero the zero section already suffices. -/
theorem approx_cusp {A : Type} [NormedCommRing A] [IsUltrametricDist A]
    [CompleteSpace A] [IsTateRing A] (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (u : Scale A c) (ha : IsPowMul (‖·‖ : A → ℝ))
    (i : ℕ) (a b : A) (ha' : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a ^ 3 - b ^ 2‖ ≤ c ^ (256 * i)) :
    ∃ x : A, ‖x‖ ≤ 1 ∧ max ‖x ^ 2 - a‖ ‖x ^ 3 - b‖ ≤ c ^ (36 * i) := by
  by_cases hi : i = 0
  · exact ⟨0, by simp, by simpa [hi] using max_le ha' hb⟩
  let ρ := c ^ (36 * i)
  have hρ : 0 ≤ ρ := pow_nonneg hc.le _
  have hρ₁ : ρ ≤ 1 := pow_le_one₀ hc.le hc'.le
  obtain ⟨B, C, E, _, _, _, _, _, _, _, _, l, r, s, t, v, H, hpB, _, hla, ⟨d, hd, hd'⟩, hn, hs, ht,
    hdiff⟩ :=
    scale_cut p hc hc' u ha (80 * i) a
  have hl (x : A) : ‖l x‖ ≤ ‖x‖ := (le_max_left ..).trans (hn x).ge
  have hr (x : A) : ‖r x‖ ≤ ‖x‖ := (le_max_right ..).trans (hn x).ge
  have hlb : ‖l b‖ ≤ c ^ (120 * i) := by
    apply le_of_sq_le_sq _ (pow_nonneg hc.le _)
    rw [← show ‖l b ^ 2‖ = ‖l b‖ ^ 2 from hpB _ (by decide), ← pow_mul]
    have h₁ := (hl _).trans h
    rw [map_sub, map_pow, map_pow] at h₁
    have h₂ : ‖l a ^ 3‖ ≤ c ^ (120 * i * 2) := by
      rw [show ‖l a ^ 3‖ = ‖l a‖ ^ 3 from hpB _ (by decide), show 120 * i * 2 = 80 * i * 3 by
        omega, pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hla _
    have h₃ := (ultrametric_sub (l a ^ 3) (l a ^ 3 - l b ^ 2)).trans
      (max_le h₂ (h₁.trans (pow_le_pow_of_le_one hc.le hc'.le (by omega))))
    rwa [sub_sub_cancel] at h₃
  let y := d * r b
  have hby : r a * y = r b := by rw [show y = d * r b from rfl, ← mul_assoc, hd, one_mul]
  have hy : ‖y ^ 2 - r a‖ ≤ ρ := by
    have he : y ^ 2 - r a = -(d ^ 2 * r (a ^ 3 - b ^ 2)) := by
      dsimp [y]
      rw [map_sub, map_pow, map_pow]
      linear_combination (r a) * (r a * d + 1) * hd
    rw [he, norm_neg]
    refine (norm_mul_le _ _).trans (le_trans (mul_le_mul ?_ ((hr _).trans h)
      (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr hc.le) (80 * i * 2))) ?_)
    · rw [pow_mul]
      exact (norm_pow_le' _ (by decide : 0 < 2)).trans (pow_le_pow_left₀ (norm_nonneg _) hd' _)
    exact inv_shift hc hc' (show 80 * i * 2 + 36 * i ≤ 256 * i by omega)
  have hty : ‖t y‖ ≤ c ^ (40 * i) := by
    dsimp [y]
    rw [map_mul, ← H.comm b]
    exact (norm_mul_le _ _).trans ((mul_le_mul ((ht _).trans hd') ((hs _).trans hlb)
      (norm_nonneg _) (by positivity)).trans (inv_shift hc hc' (by omega)))
  obtain ⟨g, k, hgk, hg, hk⟩ := hdiff (t y)
  have hbound : c⁻¹ ^ 2 * ‖t y‖ ≤ ρ :=
    (mul_le_mul_of_nonneg_left hty (sq_nonneg _)).trans
      (inv_shift hc hc' (show 2 + 36 * i ≤ 40 * i by omega))
  have hg' := hg.trans hbound
  have hk' := hk.trans hbound
  obtain ⟨x, hx₁, hx₂⟩ := H.glue g (y + k) (by rw [map_add]; exact sub_eq_iff_eq_add.mp hgk)
  have hx₁' : ‖l x‖ ≤ ρ := hx₁.symm ▸ hg'
  have hx₂' : ‖r x - y‖ ≤ ρ := by rwa [hx₂, add_sub_cancel_left]
  have hsquare : ‖x ^ 2 - a‖ ≤ ρ * max 1 ‖x‖ := by
    rw [hn (x ^ 2 - a), map_sub, map_sub, map_pow, map_pow]
    apply max_le
    · apply square_change (y := 0) hρ₁ (le_max_left ..) ((hl x).trans (le_max_right ..))
      · rwa [sub_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, norm_neg]
      exact hla.trans (pow_le_pow_of_le_one hc.le hc'.le (show 36 * i ≤ 80 * i by omega))
    exact square_change hρ₁ (le_max_left ..) ((hr x).trans (le_max_right ..)) hx₂' hy
  have hx : ‖x‖ ≤ 1 := by
    by_contra! hlarge
    rw [max_eq_right hlarge.le] at hsquare
    have hh := (norm_add_le_max (x ^ 2 - a) a).trans (max_le
      (hsquare.trans (mul_le_of_le_one_left (norm_nonneg _) hρ₁)) (ha'.trans hlarge.le))
    rw [sub_add_cancel, show ‖x ^ 2‖ = ‖x‖ ^ 2 from ha _ (by decide), sq] at hh
    exact (lt_mul_of_one_lt_left (zero_lt_one.trans hlarge) hlarge).not_ge hh
  rw [max_eq_left hx, mul_one] at hsquare
  have hax : ‖a * x - b‖ ≤ ρ := by
    rw [hn (a * x - b), map_sub, map_sub, map_mul, map_mul]
    refine max_le ((ultrametric_sub _ _).trans (max_le ?_ ?_)) ?_
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        ((hl a).trans ha')).trans hx₁')
    · exact hlb.trans (pow_le_pow_of_le_one hc.le hc'.le (show 36 * i ≤ 120 * i by omega))
    rw [← hby, ← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((hr a).trans ha')).trans hx₂')
  refine ⟨x, hx, max_le hsquare ?_⟩
  rw [show x ^ 3 - b = x * (x ^ 2 - a) + (a * x - b) by ring]
  exact (norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hsquare)) hax)

end ScottishTwenty.Shell
end
