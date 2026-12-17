module
public import LocalPerfectoid.Questions.Q20.DeepWeighted
public import LocalPerfectoid.Questions.Q20.UniformApprox
import Mathlib.Tactic.Ring

/-! # Almost q-th roots whose next power belongs to the original principal ideal -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep
open Finset TauCeti.Perfectoid Kummer Kummer.Node

universe u
variable {p : ℕ} [hp : Fact p.Prime] {S : Type u} [CommRing S] [IsIntegralPerfectoid p S]

variable (D : Data p S)

omit [IsIntegralPerfectoid p S] hp in
lemma shift_pow (e k : ℕ) : D.t (e + k) ^ (p ^ k) = D.t e := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, D.roots, ih]

omit [IsIntegralPerfectoid p S] hp in
include D in
lemma approx_pow (f : S) (k : ℕ) : ∃ x z : S, x ^ (p ^ k) + p * z = f := by
  induction k with
  | zero => exact ⟨f, 0, by simp⟩
  | succ k ih =>
    obtain ⟨x, z, hx⟩ := ih
    obtain ⟨y, hy⟩ := D.surj x
    obtain ⟨a, ha⟩ := hy.trans (sub_dvd_pow_sub_pow _ _ (p ^ k))
    exact ⟨y, z + a, by rw [pow_succ', pow_mul, ← hx, mul_add, ← ha]; ring⟩

lemma scaled (f : S) (e k : ℕ) (hk : 0 < k) :
    ∃ h : S, f ∣ h ^ (p ^ k + 1) ∧ (p : S) ∣ h ^ (p ^ k) - D.t e ^ 4 * f := by
  let R := Localization.Away (p : S)
  rcases subsingleton_or_nontrivial R with h | h
  · have := IsIntegralPerfectoid.isReduced p (A := S)
    have he : (p : S) = 0 := by
      simpa only [mul_one] using Collision.away_kernel (p := p) (R := R) (1 : S)
        (Subsingleton.elim _ _)
    have ht : D.t e = 0 := by simpa using kill_root D e (z := 1) (by rw [he, zero_mul])
    exact ⟨0, by simp, by rw [zero_pow (pow_ne_zero _ hp.out.ne_zero), ht]; simp⟩
  obtain ⟨ξ, hξ⟩ := primitive_one p
  obtain ⟨Z, hZ⟩ := roots_exists ξ hξ
  have hZk : Z.root k ∈ Fourier.D (PadicAlgCl p) p k := by
    cases k with
    | zero => omega
    | succ k =>
      apply D_of_pow (r := k) (by omega)
      rw [root_power, hZ, show k + 1 - k = 1 by omega]
      exact hξ
  obtain ⟨x, z, he⟩ := approx_pow D (D.t e * f) k
  obtain ⟨T, hT⟩ := trace_formula_at (e + k) D R Z (unit_shift D e f).unit
  change TraceFormulaAt (e + k) D Z (1 + D.t e * f) T at hT
  rw [← he] at hT
  obtain ⟨y, hy, hh⟩ := of_trace_formula D Z hZk rfl x z f (e + k) e he T hT
  refine ⟨y, hy, ?_⟩
  have hc := (hp.out.dvd_sub_pow_iff_dvd_pow_sub_pow (Commute.all _ _) k).mp hh
  rw [mul_pow, ← pow_mul, mul_comm 2, pow_mul, shift_pow, mul_pow, shift_pow] at hc
  obtain ⟨w, hw⟩ := hc
  refine ⟨w - D.t e ^ 3 * z, ?_⟩
  linear_combination hw + D.t e ^ 3 * he

/-- For q a positive power of p the exponent is q + 1, independently
of the prescribed precision. The coefficients may have p-torsion. -/
theorem sharp (f : S) (e k : ℕ) (hk : 0 < k) :
    ∃ h : S, f ∣ h ^ (p ^ k + 1) ∧ (p : S) ∣ h ^ (p ^ k) - D.t e * f := by
  have h4 : 4 ≤ p ^ 2 := by nlinarith [hp.out.two_le]
  obtain ⟨a, ha⟩ : D.t (e + 2) ^ 4 ∣ D.t e := by
    exact (pow_dvd_pow _ h4).trans (dvd_of_eq (shift_pow D e 2))
  obtain ⟨y, hy, hh⟩ := scaled D (a * f) (e + 2) k hk
  exact ⟨y, (dvd_mul_left f a).trans hy, by rw [ha, mul_assoc]; exact hh⟩

end ScottishTwenty.Fourier.Deep
end
