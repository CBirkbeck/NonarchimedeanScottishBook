module
public import LocalPerfectoid.Questions.Q20.SwanDivision
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Tame powers over a possibly singular base

The exponent in the congruence depends only on the two integers m and p.
The denominator is allowed to vanish identically on components.
-/

@[expose] public section
namespace ScottishTwenty.Tame

variable {m p k r q t : ℕ}

lemma indices [hp : Fact p.Prime] (hm : 0 < m) (hc : m.Coprime p) :
    ∃ k r : ℕ, 0 < k ∧ m * r = 1 + k * p := by
  let a := ((m : ZMod p)⁻¹).val
  have he : m * a ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul, Nat.cast_one]
    exact ZMod.mul_val_inv hc
  have ha : 1 ≤ m * a := by
    by_contra! h
    rw [show m * a = 0 by omega] at he
    have h' := Nat.modEq_zero_iff_dvd.mp he.symm
    exact hp.out.not_dvd_one h'
  obtain ⟨b, hb⟩ := he.symm.dvd'
  refine ⟨b + m, a + p, by omega, ?_⟩
  rw [mul_add, add_mul, mul_comm b]
  omega

lemma powers (he : m * r = 1 + k * p) (l : ℕ) (hl : 2 * k ≤ p ^ l) :
    k * (p ^ (l + 1) + 1 + 1) ≤ m * (p ^ l * r) ∧ (p ^ l * r) * p = p ^ (l + 1) * r := by
  rw [pow_succ, mul_left_comm m, he]
  constructor
  · simp only [mul_add, mul_one]
    nlinarith only [hl]
  · ring

variable {T : Type} [CommRing T] [IsReduced T]

/-- Root extraction with a prescribed denominator. The factor b raised to
kp in the congruence is absorbed by a fixed power of the error. -/
lemma fraction_at (d : T) [hp : Fact p.Prime] (hs : SwanSeminormal T) (hk : 0 < k)
    (he : m * r = 1 + k * p)
    (ht : k * (q + 1 + 1) ≤ m * t) (hq : t * p = q * r)
    (b h w : T) (hd : b ^ m ∣ h ^ (q + 1)) (ha : d ∣ h ^ q - w * b ^ m) :
    ∃ y : T, d ∣ (w ^ r * b - y ^ p) ^ ((q + 1) * (k * p) + 1) := by
  have hd' : (b ^ k) ^ (q + 1 + 1) ∣ (h ^ t) ^ (q + 1) := by
    rw [← pow_mul, ← pow_mul, mul_comm t, pow_mul h]
    exact (pow_dvd_pow _ ht).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hd t)
  obtain ⟨c, hc⟩ := hd'
  obtain ⟨y, hy, hy'⟩ := hs.divide (Nat.succ_pos q) hc
  let E := w ^ r * b - y ^ p
  have h₀ : d ∣ b ^ (k * p) * E := by
    have hu := ha.trans (sub_dvd_pow_sub_pow _ _ r)
    rw [← pow_mul, ← hq, pow_mul h t, ← hy, mul_pow, mul_pow, ← pow_mul b k,
      ← pow_mul b m, he, pow_add, pow_one] at hu
    convert dvd_neg.mpr hu using 1
    unfold E
    ring
  have hyb : b ∣ y ^ (q + 1) := by rw [hy']; exact dvd_mul_of_dvd_left (dvd_pow_self b hk.ne') _
  have h₁ : b ∣ E ^ (q + 1) := by
    have hE : b ∣ E - (-(y ^ p)) := by
      unfold E
      rw [sub_neg_eq_add, sub_add_cancel]
      exact dvd_mul_left _ _
    have h₂ : b ∣ (-(y ^ p)) ^ (q + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul y, mul_comm p, pow_mul]
      exact dvd_mul_of_dvd_right (hyb.trans (dvd_pow_self _ hp.out.ne_zero)) _
    simpa using dvd_add (hE.trans (sub_dvd_pow_sub_pow _ _ (q + 1))) h₂
  refine ⟨y, ?_⟩
  change d ∣ E ^ _
  rw [pow_succ, pow_mul]
  exact h₀.trans (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ _) (dvd_refl _))

lemma fraction [hp : Fact p.Prime] (hs : SwanSeminormal T) (hk : 0 < k) (he : m * r = 1 + k * p)
    (ht : k * (q + 1 + 1) ≤ m * t) (hq : t * p = q * r)
    (b h w : T) (hd : b ^ m ∣ h ^ (q + 1)) (ha : (p : T) ∣ h ^ q - w * b ^ m) :
    ∃ y : T, (p : T) ∣ (w ^ r * b - y ^ p) ^ ((q + 1) * (k * p) + 1) := by
  exact fraction_at (p : T) hs hk he ht hq b h w hd ha

end ScottishTwenty.Tame
end
