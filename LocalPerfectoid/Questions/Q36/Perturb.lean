module

public import LocalPerfectoid.Questions.Q36.Density

/-! # A perturbation with a prescribed Taylor coefficient -/

@[expose] public section
noncomputable section
namespace ScottishBookTame.Escape
open Polynomial

variable {K : Type} [NormedField K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

lemma coeff_pth (P : K[X]) (i : ℕ) :
    (P ^ p).coeff i = if p ∣ i then (P.coeff (i / p)) ^ p else 0 := by
  rw [← map_frobenius_expand, coeff_map, coeff_expand hp.out.pos]
  split <;> simp [frobenius_def, hp.out.ne_zero]

lemma coeff_low (P : K[X]) (i : ℕ) (hi : 0 < i) (hle : i ≤ p) :
    (P ^ (p ^ 2)).coeff i = 0 := by
  rw [sq, pow_mul, coeff_pth]
  split_ifs with h
  · have he := le_antisymm hle (Nat.le_of_dvd hi h)
    rw [he, Nat.div_self hp.out.pos, coeff_pth, ite_eq_right hp.out.not_dvd_one,
      zero_pow hp.out.ne_zero]
  rfl

def degree (p b : ℕ) := p ^ 2 * b + 1

def step (p b : ℕ) (P : K[X]) : K[X] := P ^ p + X ^ (degree p b)

lemma coeff_shift (x : K) (b : ℕ) :
    (taylor x (X ^ (degree p b))).coeff p = 0 := by
  let Q := (X + C x) ^ b
  rw [taylor_X_pow, degree, pow_succ, mul_comm (p ^ 2), pow_mul]
  change (Q ^ (p ^ 2) * (X + C x)).coeff p = 0
  rw [mul_add, coeff_add, coeff_mul_C, coeff_low Q _ hp.out.pos le_rfl, zero_mul, add_zero]
  have h := coeff_mul_X (Q ^ (p ^ 2)) (p - 1)
  rw [Nat.sub_add_cancel hp.out.pos] at h
  rw [h]
  exact coeff_low Q _ (by have := hp.out.two_le; omega) (Nat.sub_le ..)

omit hp in
lemma next_derivative (P : K[X]) (b : ℕ) :
    (step p b P).derivative = X ^ (p ^ 2 * b) := by
  simp [step, derivative_pow, degree]

lemma next_taylor (P : K[X]) (b : ℕ) (x t : K) :
    (taylor x (step p b P - C t)).coeff p = (P.derivative.eval x) ^ p := by
  rw [map_sub, taylor_C, coeff_sub, coeff_C_of_ne_zero hp.out.ne_zero, sub_zero, step,
    map_add, taylor_pow, coeff_add, coeff_shift, add_zero, coeff_pth, ite_eq_left (dvd_refl _),
    Nat.div_self hp.out.pos, taylor_coeff_one]

end ScottishBookTame.Escape
end
