module

public import LocalPerfectoid.Questions.Q20.Unscaled
public import TauCeti.RingTheory.Perfectoid.Integral.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Exact square-root congruences along radical ideals -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Involution

open TauCeti TauCeti.Perfectoid Kummer Fourier.Deep

variable {S : Type} [CommRing S] [IsIntegralPerfectoid 2 S] (D : Data 2 S)

lemma shift_detect (x y : S) (h : D.t 1 ∣ x ^ 2 - y ^ 2) : D.t 2 ∣ x - y := by
  rw [t_detect]
  have h₁ : (2 : S) ∣ (x ^ 2 - y ^ 2) ^ 2 := by
    have h₂ := D.dvd_t 1
    rw [Nat.cast_ofNat, pow_one] at h₂
    exact h₂.trans (pow_dvd_pow_of_dvd h _)
  rw [Nat.cast_ofNat]
  convert dvd_add h₁ (dvd_mul_right (2 : S) (-2 * x ^ 3 * y + 4 * x ^ 2 * y ^ 2 - 2 * x *
    y ^ 3)) using 1
  ring

include D in
/-- If x² is divisible by four modulo a radical ideal J, x is divisible
by two modulo J. Four exact steps suffice, with no cancellation. -/
lemma vertical_two (J : Ideal S) (hJ : J.IsRadical)
    (x c : S) (hx : x ^ 2 + 4 * c ∈ J) : ∃ a : S, x - 2 * a ∈ J := by
  let w := D.t 2
  have hw : w ^ 4 ∣ (2 : S) := by simpa using D.t_dvd 2
  have hw' : (2 : S) ∣ w ^ 4 := by simpa using D.dvd_t 2
  have hs (n : ℕ) (hn : n ≤ 4) : ∃ b : S, x - w ^ n * b ∈ J := by
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih (by omega)
      obtain ⟨z, hz⟩ := (show w ^ (n + 1) ∣ (2 : S) from (pow_dvd_pow _ hn).trans hw)
      let f := b ^ 2 + w ^ 2 * z ^ 2 * c
      have hf : (w ^ n) ^ 2 * f ∈ J := by
        have h := J.sub_mem hx (J.mul_mem_left (x + w ^ n * b) hb)
        rw [show (4 : S) = 2 ^ 2 by norm_num, hz, pow_succ] at h
        convert h using 1
        unfold f
        ring
      obtain ⟨u, hu, hu'⟩ := unscaled D f 1
      rw [pow_one] at hu hu'
      have hju : w ^ n * u ∈ J := by
        apply hJ
        refine ⟨3, ?_⟩
        rw [mul_pow, pow_succ (w ^ n) 2, mul_right_comm]
        exact J.mul_mem_right _ (J.mem_of_dvd (mul_dvd_mul (dvd_refl _) hu) hf)
      have he : D.t 1 ∣ b ^ 2 - u ^ 2 := by
        have hw2 : w ^ 2 = D.t 1 := D.roots 1
        have hv := dvd_add hu' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_of_eq hw2.symm) (z ^ 2)) c)
        convert dvd_neg.mpr hv using 1
        unfold f
        ring
      obtain ⟨t, ht⟩ := shift_detect D _ _ he
      change b - u = w * t at ht
      refine ⟨t, ?_⟩
      rw [pow_succ, mul_assoc, ← ht, mul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
      exact J.add_mem hb hju
  obtain ⟨b, hb⟩ := hs 4 le_rfl
  obtain ⟨a, ha⟩ := dvd_mul_of_dvd_left hw' b
  exact ⟨a, ha ▸ hb⟩

include D in
/-- On the discriminant locus the two conjugates meet in a scalar,
even on the characteristic-two part of that locus. -/
lemma scalar_lift (J : Ideal S) (hJ : J.IsRadical)
    (t c : S) (hf : t ^ 2 + 4 * c ∈ J) :
    ∃ a : S, t - 2 * a ∈ J ∧ a ^ 2 + c ∈ J := by
  obtain ⟨b, hb⟩ := vertical_two D J hJ t c hf
  let u := b ^ 2 + c
  have hu : 4 * u ∈ J := by
    convert J.sub_mem hf (J.mul_mem_left (t + 2 * b) hb) using 1
    unfold u
    ring
  obtain ⟨h, hh, hd⟩ := unscaled D u 1
  rw [pow_one] at hh hd
  have h₂ : 2 * h ∈ J := by
    apply hJ
    refine ⟨3, ?_⟩
    rw [mul_pow, show (2 : S) ^ 3 = 2 * 4 by norm_num, mul_assoc]
    exact J.mul_mem_left _ (J.mem_of_dvd (mul_dvd_mul (dvd_refl _) hh) hu)
  have hv : (b + h) ^ 2 + c ∈ J := by
    let a := (b + h) ^ 2 + c
    have ha : 4 * a ∈ J := by
      convert J.add_mem hu (J.mul_mem_right (4 * b + 2 * h) h₂) using 1
      unfold a u
      ring
    have hh' : D.t 1 ∣ 2 := by
      simpa using (dvd_pow_self _ (show (2 : ℕ) ^ 1 ≠ 0 by decide)).trans (D.t_dvd 1)
    have hv : D.t 1 ∣ a := by
      convert dvd_add hd (dvd_mul_of_dvd_left hh' (u + b * h)) using 1
      unfold a u
      ring
    have h4 : (4 : S) ∣ a ^ 4 := by
      have h : (2 : S) ∣ a ^ 2 := by
        have he : (2 : S) ∣ D.t 1 ^ 2 := by simpa using D.dvd_t 1
        exact he.trans (pow_dvd_pow_of_dvd hv _)
      simpa only [← pow_mul, show (2 : S) ^ 2 = 4 by norm_num] using pow_dvd_pow_of_dvd h 2
    apply hJ
    refine ⟨5, ?_⟩
    rw [pow_succ]
    exact J.mem_of_dvd (mul_dvd_mul h4 (dvd_refl a)) ha
  refine ⟨b + h, ?_, hv⟩
  rw [mul_add, ← sub_sub]
  exact J.sub_mem hb h₂

end ScottishTwenty.Involution
end
