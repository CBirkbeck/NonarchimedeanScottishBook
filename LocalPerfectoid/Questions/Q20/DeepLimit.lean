module
public import LocalPerfectoid.Questions.Q20.Projection
public import TauCeti.RingTheory.Perfectoid.Integral.Reduced
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CharP.Lemmas

/-! # Integral lifting retaining the exact exponent in a principal ideal -/

@[expose] public section
namespace ScottishTwenty.Fourier.Deep

open TauCeti TauCeti.Perfectoid ScottishTwenty.Collision

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
  {p : ℕ} [hp : Fact p.Prime] [IsLocalization.Away (p : S) R]
  [IsIntegralPerfectoid p S] (D : Kummer.Data p S) {x y : R}

local notation "μ" => algebraMap S R

variable {k d : ℕ}

/- In a reduced ring the kernel of inverting p is killed by every compatible root. -/
omit [IsIntegralPerfectoid p S] in
lemma kill_root [IsReduced S] (r : ℕ) {z : S} (hz : (p : S) * z = 0) : D.t r * z = 0 := by
  apply IsReduced.eq_zero
  refine ⟨p ^ r, ?_⟩
  obtain ⟨a, ha⟩ := D.dvd_t r
  have he : z ^ (p ^ r) = z * z ^ (p ^ r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp.out.pos _)]
  rw [mul_pow, ha, he, show (p : S) * a * (z * z ^ (p ^ r - 1)) = ((p : S) * z) *
    (a * z ^ (p ^ r - 1)) by ring,
    hz, zero_mul]

/-- One small root absorbs the initial integral denominators, and one
more kills the torsion of the lifted relation. Neither cost changes d. -/
theorem power_limit (r : ℕ) (hd₀ : 0 < d) (w f : S) (a b : ℕ → R)
    (ha : ∃ c : R, IsIntegral S c ∧ a 0 - μ w = μ (D.t k) * c)
    (hb : IsIntegral S (b 0))
    (hc : ∀ n, IntegralBound S p (n + 2) (a (n + 1) - a n))
    (hc' : ∀ n, IntegralBound S p (n + 2) (b (n + 1) - b n))
    (hd : ∀ n, IntegralBound S p (n + 1) ((a n) ^ d - μ f * b n)) :
    ∃ h : S, f ∣ h ^ d ∧ (p : S) ∣ (h - D.t r ^ 2 * w) ^ (p ^ k) := by
  have := IsIntegralPerfectoid.isReduced p (A := S)
  let t := D.t r
  let A (n : ℕ) := μ t * a n
  let B (n : ℕ) := μ t ^ d * b n
  have ha' : ∃ u : S, A 0 = μ u ∧ (p : S) ∣ (u - t * w) ^ (p ^ k) := by
    obtain ⟨c, hc₀, he⟩ := ha
    obtain ⟨v, hv⟩ := D.integral_image r hc₀
    refine ⟨D.t k * v + t * w, ?_, ?_⟩
    · rw [map_add, map_mul, hv, map_mul]
      unfold A t
      linear_combination μ (D.t r) * he
    · rw [add_sub_cancel_right, mul_pow]
      exact dvd_mul_of_dvd_left (D.dvd_t k) _
  have hb' : ∃ v : S, B 0 = μ v := by
    obtain ⟨v, hv⟩ := D.integral_image r hb
    refine ⟨t ^ (d - 1) * v, ?_⟩
    rw [map_mul, hv, map_pow]
    unfold B t
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd₀]
  have hc₁ (n : ℕ) : Small μ p (n + 1) (A (n + 1) - A n) := by
    apply D.small_integral
    unfold A
    rw [← mul_sub, mul_comm]
    exact (hc n).mul isIntegral_algebraMap
  have hc₂ (n : ℕ) : Small μ p (n + 1) (B (n + 1) - B n) := by
    apply D.small_integral
    unfold B
    rw [← mul_sub, mul_comm]
    exact (hc' n).mul (isIntegral_algebraMap.pow _)
  have hd' (n : ℕ) : Small μ p n (A n ^ d - μ f * B n) := by
    apply D.small_integral
    have ht : IsIntegral S (μ t) := isIntegral_algebraMap
    rw [show A n ^ d - μ f * B n = (a n ^ d - μ f * b n) * μ t ^ d by
      unfold A B; rw [mul_pow]; ring]
    exact (hd n).mul (ht.pow d)
  obtain ⟨u, hu, hu'⟩ := ha'
  obtain ⟨v, hv⟩ := hb'
  obtain ⟨h, hh, ha⟩ := lift_limit A hu hc₁
  obtain ⟨q, _, hb⟩ := lift_limit B hv hc₂
  have he : (p : S) ∣ (h - t * w) ^ (p ^ k) := by
    have hx : (p : S) ∣ (h - t * w) - (u - t * w) := by simpa using hh
    simpa using dvd_add (hx.trans (sub_dvd_pow_sub_pow _ _ (p ^ k))) hu'
  have hev : (p : S) * (h ^ d - f * q) = 0 := by
    apply kill_small (φ := μ) away_kernel
    intro n
    have h₁ := ((ha n).pow_sub d).down (Nat.le_succ n)
    have h₂ := (hb n).down (Nat.le_succ n)
    have h₄ := (small_map (φ := μ) f).mul h₂
    rw [zero_add] at h₄
    convert (hd' n).sub (h₁.sub h₄) using 1
    simp only [map_sub, map_mul, map_pow]
    ring
  refine ⟨t * h, ⟨t ^ d * q, ?_⟩, ?_⟩
  · have hz : t * (h ^ d - f * q) = 0 := kill_root D r hev
    rw [mul_pow, mul_left_comm f, ← sub_eq_zero, ← mul_sub]
    exact (show t ^ d * (h ^ d - f * q) = 0 by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hd₀, pow_succ]
      rw [mul_assoc, hz, mul_zero])
  · change (p : S) ∣ (t * h - t ^ 2 * w) ^ (p ^ k)
    rw [sq, mul_assoc, ← mul_sub, mul_pow]
    exact dvd_mul_of_dvd_right he _

end ScottishTwenty.Fourier.Deep
end
