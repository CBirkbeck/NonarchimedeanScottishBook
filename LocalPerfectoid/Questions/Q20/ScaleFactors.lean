module

public import LocalPerfectoid.Questions.Q20.VerticalBound
public import LocalPerfectoid.Questions.Q20.SwanCriterion
import Mathlib.Tactic.Ring

/-! # Cutting the cyclotomic period into small factors -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical

open TauCeti TauCeti.Perfectoid Kummer Fourier.Deep

open SwanSeminormal

variable {p : ℕ} [hp : Fact p.Prime] {S : Type} [CommRing S] [IsIntegralPerfectoid p S]
  (D : Data p S)

include D in
/-- Extract the required fractional part of a cyclotomic parameter by
Swan division. Neither parameter need be a nonzerodivisor. -/
lemma factors {v : S} (hv : Associated (v ^ (p - 1)) (p : S)) :
    ∃ (n : ℕ) (r : S), v = D.t 3 ^ n * r ∧ r ∣ D.t 3 ∧ D.t 3 ∣ r ^ (p - 1) := by
  have : IsReduced S := IsIntegralPerfectoid.isReduced p
  have hs : SwanSeminormal S := Content.integral_perfectoid_swan p
  let t := D.t 3
  let e := p - 1
  let n := p ^ 2 + p + 1
  have hn : 0 < n := Nat.succ_pos _
  have he : 0 < e := Nat.sub_pos_of_lt hp.out.one_lt
  have hm : e * n + 1 = p ^ 3 := by
    have hp' : p = e + 1 := (Nat.sub_add_cancel hp.out.pos).symm
    unfold n
    rw [hp']
    ring
  obtain ⟨u, hu⟩ : Associated (t ^ (e * n + 1)) (v ^ e) := by
    rw [hm]
    refine (show Associated (t ^ (p ^ 3)) (p : S) from ⟨D.e, ?_⟩).trans hv.symm
    have ht : t ^ (p ^ 3) = D.t 0 := shift_pow D 0 3
    rw [D.base, ht, mul_comm]
  have hx : v ^ (e * n) = (t ^ n) ^ (e * n + 1) * (u : S) ^ n := by
    rw [pow_mul, ← hu, mul_pow, ← pow_mul, ← pow_mul t n, mul_comm (e * n + 1)]
  obtain ⟨r, hr, hr'⟩ := hs.divide (Nat.mul_pos he hn) hx
  have h₁ : Supported (t ^ n) r :=
    Branch.support_of_power (Nat.mul_pos he hn) (dvd_of_mul_right_eq _ hr'.symm)
  have h₂ : Supported (t ^ n) t := Branch.support_of_power hn (dvd_refl _)
  have h₃ : Supported (t ^ n) (t * (u : S)) := fun z hz ↦ by
    rw [mul_right_comm, h₂ z hz, zero_mul]
  have h : r ^ e = t * (u : S) := by
    apply (h₁.pow he).cancel h₃ (n := e)
    rw [← mul_pow, hr, ← hu, pow_succ, mul_assoc, ← pow_mul, mul_comm n e]
  refine ⟨n, r, hr.symm, ?_, ?_⟩
  · apply u.isUnit.dvd_mul_right.mp
    rw [← h]
    exact dvd_pow_self _ he.ne'
  · change t ∣ r ^ e
    rw [h]
    exact dvd_mul_right _ _

lemma small_detect {w : S} (hw : w ∣ D.t 3) {m : ℕ} (hm : D.t 3 ∣ w ^ m)
    {x y : S} (hx : w ^ (p ^ 2) ∣ x ^ (p ^ 2) - y ^ (p ^ 2)) : w ∣ x - y := by
  have : IsReduced S := IsIntegralPerfectoid.isReduced p
  obtain ⟨r, hr⟩ := hw
  have hp' : w ^ (p ^ 2) ∣ (p : S) :=
    (pow_dvd_pow_of_dvd (show w ∣ D.t 3 from ⟨r, hr⟩) _).trans
      ((pow_dvd_pow _ (Nat.pow_le_pow_right hp.out.pos (show 2 ≤ 3 by decide))).trans (D.t_dvd 3))
  have hpow : w ^ (p ^ 2) ∣ (x - y) ^ (p ^ 2) := by
    let J := Ideal.span ({w ^ (p ^ 2)} : Set S)
    let u := Ideal.Quotient.mk J
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change u _ = 0
    cases subsingleton_or_nontrivial (S ⧸ J) with
    | inl h => exact h.elim _ _
    | inr h =>
      have : CharP (S ⧸ J) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
        rw [← map_natCast u]; exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr hp'))
      rw [map_pow, map_sub, sub_pow_char_pow, ← map_pow, ← map_pow, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)
  obtain ⟨z, hz⟩ := (t_detect D 3 ((x - y) * r)).mpr (by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_mul, mul_pow]
    apply (D.dvd_t 3).trans
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_mul, hr, mul_pow]
    exact pow_dvd_pow_of_dvd (mul_dvd_mul hpow (dvd_refl _)) _)
  have hs : Supported r w := Branch.support_of_power (n := m + 1) (Nat.succ_pos _)
    ((dvd_of_mul_left_eq w hr.symm).trans (hm.trans (pow_dvd_pow _ (Nat.le_succ _))))
  have ht : Supported r (x - y) := by
    have ht' : Supported w (x - y) := Branch.support_of_power (pow_pos hp.out.pos 2)
      ((dvd_pow_self _ (pow_ne_zero 2 hp.out.ne_zero)).trans hpow)
    exact fun a ha ↦ ht' _ (hs a ha)
  exact ⟨z, ht.cancel (fun a ha ↦ by rw [mul_right_comm, hs a ha, zero_mul]) (n := 1)
    (by rw [pow_one, mul_comm r, hz, hr]; ring)⟩

end ScottishTwenty.Vertical
end
