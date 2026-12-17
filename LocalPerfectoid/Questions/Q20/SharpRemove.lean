module

public import LocalPerfectoid.Questions.Q20.Sharp
public import TauCeti.RingTheory.Perfectoid.Integral.IteratedFrobenius
import Mathlib.Tactic.LinearCombination

/-! # Removing the scalar loss in the Fourier approximation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep
open TauCeti.Perfectoid Kummer

variable {S : Type*} [CommRing S]

/-- A small scalar can be removed at the cost of one exponent, even
if it is a zero divisor. The error is both killed by v and divisible by v. -/
lemma remove_loss [IsReduced S] {q : ℕ} (hq : 0 < q) {x f v c : S}
    (hx : c ∣ x ^ q - f) (hd : f ∣ v * x ^ (q + 1))
    (hr : ∀ a : S, c ∣ a ^ q → v ^ 2 ∣ a) : f ∣ x ^ (q + 2) := by
  obtain ⟨u, hu⟩ := hd
  rw [pow_succ] at hu
  have hh : c ∣ (x * (u - v * x)) ^ q := by
    rw [mul_pow]
    have he : x ^ q * (u - v * x) = (x ^ q - f) * u := by linear_combination -hu
    exact (dvd_mul_of_dvd_left hx u).trans ((dvd_of_eq he.symm).trans
      (mul_dvd_mul_left _ (dvd_pow_self _ hq.ne')))
  obtain ⟨b, hb⟩ := hr _ hh
  refine ⟨x ^ 2 + v * b, ?_⟩
  let E := x ^ (q + 2) - f * (x ^ 2 + v * b)
  have hE : v * E = 0 := by
    unfold E
    rw [pow_add]
    linear_combination x * hu + f * hb
  have hv : v ∣ E := by
    have hv' : v ∣ x ^ q - f := by
      exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hr _ (hx.trans (dvd_pow_self _ hq.ne')))
    unfold E
    rw [pow_add, mul_add, ← sub_sub, ← sub_mul]
    exact dvd_sub (dvd_mul_of_dvd_left hv' _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨a, ha⟩ := hv
  apply sub_eq_zero.mp
  apply IsReduced.eq_zero
  refine ⟨2, ?_⟩
  change E ^ 2 = 0
  rw [sq, ha, mul_right_comm, ← ha, hE, zero_mul]

variable {p : ℕ} [hp : Fact p.Prime] [IsIntegralPerfectoid p S] (D : Data p S)

lemma t_detect (k : ℕ) (a : S) : D.t k ∣ a ↔ (p : S) ∣ a ^ (p ^ k) := by
  apply IsIntegralPerfectoid.dvd_iff_natCast_dvd_pow_pow
  exact le_antisymm
    (Ideal.span_singleton_le_span_singleton.mpr (D.dvd_t k))
    (Ideal.span_singleton_le_span_singleton.mpr (D.t_dvd k))

omit [IsIntegralPerfectoid p S] in
lemma t_mono {i j : ℕ} (h : i ≤ j) : D.t j ∣ D.t i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)).trans (dvd_of_eq (shift_pow D i k))

end ScottishTwenty.Fourier.Deep
end
