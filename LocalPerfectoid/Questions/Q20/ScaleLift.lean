module

public import LocalPerfectoid.Questions.Q20.ScaleFactors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Division modulo any radical ideal in an integral perfectoid ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical

open TauCeti TauCeti.Perfectoid Kummer Fourier.Deep

open SwanSeminormal

variable {p : ℕ} [hp : Fact p.Prime] {S : Type} [CommRing S] [IsIntegralPerfectoid p S]
  (D : Data p S)

include D in
lemma cut (J : Ideal S) (hJ : J.IsRadical) {a v c : S}
    (ha : a ^ (p ^ 2) - v ^ (p ^ 2) * c ∈ J)
    {u w : S} (hw : w ∣ D.t 3) {m : ℕ} (hm : D.t 3 ∣ w ^ m)
    (hd : u * w ∣ v) (hb : ∃ b, a - u * b ∈ J) : ∃ b, a - u * w * b ∈ J := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨z, rfl⟩ := hd
  let f := b ^ (p ^ 2) - w ^ (p ^ 2) * z ^ (p ^ 2) * c
  have hu : u ^ (p ^ 2) * f ∈ J := by
    have hx := J.mem_of_dvd (sub_dvd_pow_sub_pow a (u * b) (p ^ 2)) hb
    convert J.sub_mem ha hx using 1
    unfold f
    rw [mul_pow, mul_pow, mul_pow]
    ring
  obtain ⟨h, hh, he⟩ := unscaled D f 2
  have hj : u * h ∈ J := by
    apply hJ
    refine ⟨p ^ 2 + 1, ?_⟩
    rw [mul_pow]
    exact J.mem_of_dvd (mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ _)) hh) hu
  have hs : w ^ (p ^ 2) ∣ b ^ (p ^ 2) - h ^ (p ^ 2) := by
    have ht : w ^ (p ^ 2) ∣ D.t 1 :=
      (pow_dvd_pow_of_dvd hw _).trans (dvd_of_eq (shift_pow D 1 2))
    convert dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right (w ^ (p ^ 2)) (z ^ (p ^ 2))) c)
      (ht.trans he) using 1
    unfold f
    ring
  obtain ⟨x, hx⟩ := small_detect D hw hm hs
  refine ⟨x, ?_⟩
  rw [mul_assoc, ← hx, mul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
  exact J.add_mem hb hj

/-- Exact divisibility by the cyclotomic period in any reduced quotient
when a corresponding Frobenius square is divisible. -/
lemma descend (J : Ideal S) (hJ : J.IsRadical) {a v c : S}
    (hv : Associated (v ^ (p - 1)) (p : S))
    (ha : a ^ (p ^ 2) - v ^ (p ^ 2) * c ∈ J) : ∃ b, a - v * b ∈ J := by
  obtain ⟨D⟩ := data_of_integral p S
  obtain ⟨n, r, hr, hr₁, hr₂⟩ := factors D hv
  have h (k : ℕ) (hk : k ≤ n) : ∃ b, a - D.t 3 ^ k * b ∈ J := by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      rw [pow_succ]
      exact cut D J hJ ha (dvd_refl _) (dvd_pow_self _ (show 1 ≠ (0 : ℕ) by decide))
        (by rw [← pow_succ, hr]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _) (ih (by omega))
  rw [hr]
  exact cut D J hJ ha hr₁ hr₂ (dvd_of_eq hr.symm) (h n le_rfl)

variable {R : Type} [CommRing R] [IsReduced R] (j : S →+* R)

/-- Elements killed by p admit a scalar p-th root if their p-th power
is scalar. This step corrects the vertical part without dividing by p. -/
lemma vertical {x : R} {a : S} (hx : (p : R) * x = 0) (ha : x ^ p = j a) :
    ∃ h : S, x = j h := by
  obtain ⟨D⟩ := data_of_integral p S
  obtain ⟨h, hh, he⟩ := unscaled D a 1
  rw [pow_one] at hh he
  have hp' : (p : R) * j h = 0 := by
    apply IsReduced.eq_zero
    refine ⟨p + 1, ?_⟩
    obtain ⟨u, hu⟩ := map_dvd j hh
    rw [mul_pow, ← map_pow, hu, ← ha, pow_succ, ← mul_assoc, mul_right_comm _ _ (x ^ p), ← mul_pow,
      hx, zero_pow hp.out.ne_zero, zero_mul, zero_mul]
  have he' : j (D.t 1) ∣ j h ^ p - x ^ p := by
    rw [ha, ← map_pow, ← map_sub]
    exact map_dvd j he
  have hv : (p : R) ∣ (j h ^ p - x ^ p) ^ p := by
    have hd := map_dvd j (D.dvd_t 1)
    rw [map_natCast, pow_one, map_pow] at hd
    exact hd.trans (pow_dvd_pow_of_dvd he' p)
  have heq : j h ^ p = x ^ p := by
    obtain ⟨c, hc⟩ := hv
    have hx' : (p : R) * x ^ p = 0 := by
      rw [← Nat.sub_add_cancel hp.out.pos, pow_succ', Nat.sub_add_cancel hp.out.pos, ← mul_assoc,
        hx, zero_mul]
    have hh' : (p : R) * j h ^ p = 0 := by
      rw [← Nat.sub_add_cancel hp.out.pos, pow_succ', Nat.sub_add_cancel hp.out.pos, ← mul_assoc,
        hp', zero_mul]
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    refine ⟨p + 1, ?_⟩
    rw [pow_succ, hc, mul_right_comm, mul_sub, hx', hh', sub_self, zero_mul]
  obtain ⟨z, hz⟩ := exists_add_pow_prime_eq hp.out (x - j h) (j h)
  rw [sub_add_cancel, mul_right_comm (p : R) _ (j h), hp', zero_mul, zero_mul,
    add_zero, heq] at hz
  exact ⟨h, sub_eq_zero.mp (IsReduced.eq_zero _ ⟨p, by linear_combination -hz⟩)⟩

/-- A scalar multiple and a power jointly detect scalarity along the
collision. The target is only required to be reduced. -/
theorem scalar {v a b : S} (hv : Associated (v ^ (p - 1)) (p : S))
    (x : R) (ha : j a = j v * x) (hb : x ^ p = j b) : ∃ c : S, x = j c := by
  have hd : a ^ (p ^ 2) - v ^ (p ^ 2) * b ^ p ∈ RingHom.ker j := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_pow, map_pow, ha, mul_pow,
      show p ^ 2 = p * p by ring, pow_mul x, hb, sub_self]
  have hJ : (RingHom.ker j).IsRadical := by
    rintro z ⟨n, hn⟩
    rw [RingHom.mem_ker, map_pow] at hn
    exact RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨n, hn⟩)
  obtain ⟨c, hc⟩ := descend _ hJ hv hd
  rw [RingHom.mem_ker, map_sub, map_mul, ha, ← mul_sub] at hc
  have hp' : (p : R) * (x - j c) = 0 := by
    obtain ⟨u, hu⟩ := map_dvd j
      ((dvd_pow_self _ (Nat.sub_pos_of_lt hp.out.one_lt).ne').trans hv.dvd)
    rw [map_natCast] at hu
    rw [hu, mul_right_comm, hc, zero_mul]
  obtain ⟨z, hz⟩ := exists_add_pow_prime_eq hp.out (x - j c) (j c)
  rw [sub_add_cancel, hp', zero_mul, zero_mul, add_zero, hb] at hz
  obtain ⟨e, he⟩ := vertical j hp' (a := b - c ^ p)
    (by rw [map_sub, map_pow, hz, add_sub_cancel_right])
  exact ⟨e + c, by rw [map_add, ← he, sub_add_cancel]⟩

end ScottishTwenty.Vertical
end
