module

public import LocalPerfectoid.Questions.Q20.WeightedRoot
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Arbitrary positive slopes with p-power denominators

Given a lower cutoff for the value of x, one element realizes the exact
prescribed slope above the cutoff and loses an arbitrarily small amount
in the exponent globally. The element lies in the radical of x.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep
open TauCeti.Perfectoid Kummer Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S]

lemma exponent_tendsto (p : ℕ) [hp : Fact p.Prime] (d N : ℕ) :
    Tendsto (fun k : ℕ ↦ exponent (p ^ (d + k)) N) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ ↦ ((p ^ (d + k) : ℕ) : ℝ) + 1) atTop atTop := by
    have ht : Tendsto (fun k : ℕ ↦ d + k) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_add_left k d) tendsto_id
    have hq : Tendsto (fun k : ℕ ↦ ((p ^ (d + k) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).comp ht)
    exact tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right zero_le_one) hq
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp h)
  simp only [sub_zero] at h'
  have ht := h'.pow N
  rw [one_pow] at ht
  apply ht.congr'
  filter_upwards with k
  change (1 - (((p ^ (d + k) : ℕ) : ℝ) + 1)⁻¹) ^ N = _
  unfold exponent
  congr 1
  field_simp
  ring

private lemma small_error {r t e : ℝ} {N : ℕ}
    (hr : 0 < r) (hr' : r < 1) (ht : t ≤ 1) (hx : r ^ N ≤ t)
    (he : 1 < ((N + 1 : ℕ) : ℝ)⁻¹ + e) : r * t ^ e < t := by
  have ht' := (pow_pos hr N).trans_le hx
  have h : r < t ^ ((N + 1 : ℕ) : ℝ)⁻¹ := by
    rw [Real.lt_rpow_inv_iff_of_pos hr.le ht'.le (by positivity), Real.rpow_natCast, pow_succ]
    exact (mul_lt_of_lt_one_right (pow_pos hr _) hr').trans_le hx
  apply (mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos ht' e)).trans_le
  rw [← Real.rpow_add ht']
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht' ht he.le

/-- At exponents m/p^d, any strict lower slope gives a uniform estimate
while the exact slope is reached above the prescribed threshold. -/
theorem exists_weighted_slope [IsIntegralPerfectoid p S] (D : Data p S) (x π : S)
    (hd : π ∣ D.t 1) (hu : ∀ k : ℕ, ∃ u : S, u ^ (p ^ k) = π)
    (N m d : ℕ) (hm : 0 < m) {l : ℝ} (hl : l < m / (p : ℝ) ^ d) :
    ∃ U ∈ (Ideal.span {x}).radical,
      ∀ v : MulRingSeminorm S, IsNonarchimedean v → (∀ a, v a ≤ 1) →
        0 < v π → v π < 1 → v U ≤ v x ^ l ∧
          (v π ^ N ≤ v x → v U = v x ^ (m / (p : ℝ) ^ d)) := by
  have hp' : 0 < p := hp.out.pos
  let s : ℝ := m / (p : ℝ) ^ d
  have hs : 0 < s := by unfold s; positivity
  let a : ℝ := ((N + 1 : ℕ) : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have he := exponent_tendsto p d (N + 1)
  have hm' : ∀ᶠ k : ℕ in atTop, l < exponent (p ^ (d + k)) (N + 1) * s :=
    (he.mul_const s).eventually (lt_mem_nhds (by rw [one_mul]; exact hl))
  have ha' : ∀ᶠ k : ℕ in atTop, 1 < a + exponent (p ^ (d + k)) (N + 1) :=
    (he.const_add a).eventually (lt_mem_nhds (by linarith))
  obtain ⟨k, hk, hk'⟩ := (hm'.and ha').exists
  obtain ⟨u, h⟩ := hu (d + k)
  obtain ⟨H, hH, hv⟩ := exists_weighted D x (d + k) (N + 1) π u hd h
  have hpow : (↑(p ^ (d + k) : ℕ) : ℝ) * s = ↑(m * p ^ k : ℕ) := by
    simp only [Nat.cast_mul, Nat.cast_pow, pow_add, s]
    field_simp
  refine ⟨H ^ (m * p ^ k), Ideal.mem_of_dvd _ (dvd_pow_self _ (by positivity)) hH, ?_⟩
  intro v hna hb hr hr'
  obtain ⟨hb', he'⟩ := hv v hna hb
  have heq : v (H ^ (m * p ^ k)) = (v H ^ (p ^ (d + k))) ^ s := by
    rw [map_pow, ← Real.rpow_natCast_mul (apply_nonneg v H), hpow, Real.rpow_natCast]
  rw [heq]
  constructor
  · apply (Real.rpow_le_rpow (pow_nonneg (apply_nonneg v H) _) hb' hs.le).trans
    rw [← Real.rpow_mul (apply_nonneg v x)]
    exact Real.rpow_le_rpow_of_exponent_ge_of_imp (apply_nonneg _ _) (hb _) hk.le
      (fun _ h ↦ ((mul_pos (exponent_pos (pow_pos hp' _) _) hs).ne' h).elim)
  intro hx
  have hπ : π ∣ (p : S) :=
    hd.trans ((dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)).trans (D.t_dvd 1))
  have herr := small_error hr hr' (hb _) hx hk'
  have he'' : v H ^ (p ^ (d + k)) = v x := he'
    (by rw [pow_succ]; exact (mul_lt_of_lt_one_right (pow_pos hr _) hr').trans_le hx)
    ((mul_le_mul_of_nonneg_right (semile_of_dvd v hb hπ)
      (Real.rpow_nonneg (apply_nonneg _ _) _)).trans_lt herr)
  rw [he'']

/-- A common lower slope and a variable steeper slope for summing the
separate approximants. -/
theorem exists_weighted_alt [IsIntegralPerfectoid p S] (D : Data p S) (x π : S)
    (hd : π ∣ D.t 1) (hu : ∀ k : ℕ, ∃ u : S, u ^ (p ^ k) = π)
    (a b : ℕ) (_ha : 32 ≤ p ^ a) :
    ∃ U : S, ∀ v : MulRingSeminorm S, IsNonarchimedean v → (∀ a, v a ≤ 1) →
      0 < v π → v π < 1 →
      v U ≤ v x ^ ((p ^ a : ℝ)⁻¹ + (2 * p ^ (a + b) : ℝ)⁻¹) ∧
        (v π ^ (p ^ (a + b)) ≤ v x → v U = v x ^ ((p ^ a : ℝ)⁻¹ + (p ^ (a + b) : ℝ)⁻¹)) := by
  have hp' := hp.out.pos
  have e : ((p ^ b + 1 : ℕ) : ℝ) / (p : ℝ) ^ (a + b) = (p ^ a : ℝ)⁻¹ + (p ^ (a + b) : ℝ)⁻¹ := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, pow_add]
    field_simp
  have h : (p ^ a : ℝ)⁻¹ + (2 * p ^ (a + b) : ℝ)⁻¹ < ((p ^ b + 1 : ℕ) : ℝ) / (p : ℝ) ^ (a + b) := by
    rw [e]
    apply add_lt_add_right
    simpa only [one_div] using one_div_lt_one_div_of_lt (by positivity)
      (show (p ^ (a + b) : ℝ) < 2 * p ^ (a + b) by
        linarith [show 0 < (p ^ (a + b) : ℝ) by positivity])
  obtain ⟨U, _, hU⟩ := exists_weighted_slope D x π hd hu (p ^ (a + b)) (p ^ b + 1) (a + b)
    (Nat.succ_pos _) h
  rw [e] at hU
  exact ⟨U, hU⟩

end ScottishTwenty.Fourier.Deep
end
