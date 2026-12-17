module
public import LocalPerfectoid.Questions.Q20.SwanDivision
public import LocalPerfectoid.Questions.Q20.UniformApprox
import Mathlib.Tactic.Linarith

/-! # Scalar functionals on a seminormal integral lattice -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti.Perfectoid

variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T] [IsReduced T]
    (hs : SwanSeminormal T) {v : T} {d : S} {n : ℕ} (hn : 0 < n)
    (hd : algebraMap S T d ∣ v ^ n)
local notation "j" => algebraMap S T

include hs hd hn in
/-- A power of a scalar divisible by d lets us divide a scalar multiple
of v by d. Neither d nor v is required to be regular. -/
theorem divide (h : S) {k : ℕ} (hk : n ≤ k) (hh : d ∣ h ^ (k + 1)) :
    j d ∣ j h ^ k * v := by
  let m := (k + 1) * n
  have hm : 0 < m := Nat.mul_pos (Nat.succ_pos _) hn
  have he : m + 1 ≤ k * n + (k + 1) := by unfold m; rw [add_mul, one_mul]; omega
  have hw : j d ^ (m + 1) ∣ (j h ^ k * v) ^ m := by
    apply (pow_dvd_pow _ he).trans
    rw [pow_add, mul_pow]
    apply mul_dvd_mul
    · rw [← pow_mul, show k * m = (k + 1) * (k * n) by
        unfold m; ring, pow_mul (j h) (k + 1), ← map_pow j h]
      exact pow_dvd_pow_of_dvd (map_dvd j hh) _
    rw [show m = n * (k + 1) by unfold m; rw [mul_comm], pow_mul]
    exact pow_dvd_pow_of_dvd hd _
  obtain ⟨c, hc⟩ := hw
  obtain ⟨x, hx, _⟩ := hs.divide hm hc
  exact ⟨x, hx.symm⟩

variable (q : Ideal S) [hq : q.IsPrime] (l : T →ₗ[S] S) (hl : l v ∉ q)

include hs hd hn hl in
/-- At a prime where v has a unit coordinate, the radical of (d)
has bounded exponent in the local ring. -/
theorem bounded {h : S} (hh : h ∈ (Ideal.span {d}).radical) :
    ∃ s : S, s ∉ q ∧ d ∣ s * h ^ n := by
  obtain ⟨k, hk⟩ := hh
  suffices h' : ∀ m : ℕ, m ≤ k → (∃ s : S, s ∉ q ∧ d ∣ s * h ^ m) →
      ∃ s : S, s ∉ q ∧ d ∣ s * h ^ n from
    h' k le_rfl ⟨1, q.primeCompl.one_mem, by rw [one_mul]; exact Ideal.mem_span_singleton.mp hk⟩
  intro m
  induction m with
  | zero =>
    rintro _ ⟨s, hs, hd⟩
    rw [pow_zero, mul_one] at hd
    exact ⟨s, hs, dvd_mul_of_dvd_left hd _⟩
  | succ m ih =>
    rintro hmk ⟨s, hs', hd'⟩
    by_cases he : n ≤ m
    · have hd'' : d ∣ (s * h) ^ (m + 1) := by
        rw [mul_pow]
        exact hd'.trans (mul_dvd_mul (dvd_pow_self _ (Nat.succ_ne_zero m)) (dvd_refl _))
      obtain ⟨z, hz⟩ := divide hs hn hd (s * h) he hd''
      have hh := congrArg l hz
      rw [← map_pow, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, mul_pow] at hh
      refine ih (by omega) ⟨s ^ m * l v, q.primeCompl.mul_mem (q.primeCompl.pow_mem
        (show s ∈ q.primeCompl from hs') _) hl, l z, ?_⟩
      rw [← hh, mul_right_comm]
    exact ⟨s, hs', hd'.trans (mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega)))⟩

end ScottishTwenty.Content
end
