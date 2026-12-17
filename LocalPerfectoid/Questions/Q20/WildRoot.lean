module
public import LocalPerfectoid.Questions.Q20.TameAction
import Mathlib.Tactic.Ring

/-! # Swan division of a Fourier component at a wild branch -/

@[expose] public section
namespace ScottishTwenty.Branch
open SwanSeminormal

variable {T : Type} [CommRing T] [IsReduced T] {p l : ℕ}

lemma support_of_power {b x : T} {n : ℕ} (hn : 0 < n) (h : b ∣ x ^ n) :
    Supported b x := by
  rintro z hz
  obtain ⟨y, hy⟩ := h
  obtain ⟨m, hm⟩ := dvd_pow_self z hn.ne'
  exact IsReduced.eq_zero _ ⟨n, by rw [mul_pow, hy, hm, mul_mul_mul_comm, hz, zero_mul]⟩

lemma divide (hp : 2 ≤ p) (hs : SwanSeminormal T) (F h z : T)
    (hh : h ^ (l * p + 1) = F ^ p * z) :
    ∃ d, F * d = h ^ (l + 1) ∧ d ^ p = h ^ (p - 1) * z ∧ Supported F d := by
  let k := l * p + 1
  have hl : p * (l + 1) = k + 1 + (p - 2) := by unfold k; rw [mul_add, mul_one, mul_comm p l]; omega
  have h₁ : (h ^ (l + 1)) ^ k = F ^ (k + 1) * (F ^ (p - 2) * z ^ (l + 1)) := by
    rw [← pow_mul, mul_comm (l + 1), pow_mul, show h ^ k = F ^ p * z from hh, mul_pow, ← pow_mul,
      hl, pow_add, mul_assoc]
  obtain ⟨d, hd, hd'⟩ := hs.divide (Nat.succ_pos _) h₁
  have hd'' := support_of_power (Nat.succ_pos _) (dvd_of_mul_right_eq _ hd'.symm)
  refine ⟨d, hd, ?_, hd''⟩
  have hf := support_of_power (Nat.succ_pos _) (show F ∣ h ^ (l * p + 1) by
    rw [hh]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have hf' : Supported F (h ^ (p - 1) * z) := by
    intro w hw
    rw [mul_right_comm, (hf.pow (Nat.sub_pos_of_lt (by omega : 1 < p))) _ hw, zero_mul]
  apply (hd''.pow (show 0 < p by omega)).cancel (n := p) hf'
  rw [← mul_pow, hd, ← pow_mul, show (l + 1) * p = l * p + 1 + (p - 1) by
    rw [add_mul, one_mul]; omega,
    pow_add, hh]
  ring

lemma eigen {F d a ζ : T} (g : T →+* T) (hg : ∀ x, g^[p] x = x)
    (hp : 0 < p) (hF : ζ * g F = F) (hd : F * d = a) (ha : g a = a)
    (hs : Supported F d) : g d = ζ * d := by
  have h₁ : Supported (g F) (g d) := by
    intro z hz
    let w := g^[p - 1] z
    have hw : g w = z := by
      unfold w
      rw [← Function.iterate_succ_apply' g (p - 1) z, show (p - 1).succ = p by omega, hg]
    have hinj : Function.Injective g := Function.LeftInverse.injective
      (show Function.LeftInverse (g^[p - 1]) g by
        intro x; rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, hg])
    have hzero : F * w = 0 := hinj (by rw [map_mul, hw, hz, map_zero])
    rw [← hw, ← map_mul, hs _ hzero, map_zero]
  have h₂ : Supported (g F) (ζ * d) := by
    intro z hz
    rw [mul_assoc, hs _ (by rw [← hF, mul_assoc, hz, mul_zero]), mul_zero]
  apply h₁.cancel (n := 1) h₂
  rw [pow_one, ← map_mul, hd, ha, ← mul_assoc, mul_comm (g F), hF, hd]

end ScottishTwenty.Branch
end
