module

public import LocalPerfectoid.Questions.Q36.Perturb

/-! # Moving to a nearby root while avoiding an algebraic candidate -/

@[expose] public section
noncomputable section
namespace ScottishBookTame.Escape
open Polynomial

variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] {n b c : ℕ} {P : K[X]}
    {x t : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)

omit [CharP K p] in
lemma growth (hc : p * b + n + 2 ≤ c) :
    p ^ 2 * b * p + (n + 2) * p < degree p c := by
  have h : p ≤ p ^ 2 := by simpa using pow_le_pow_right₀ hp.out.one_lt.le (show 1 ≤ 2 by decide)
  unfold degree
  have h₁ := Nat.mul_le_mul_left (p ^ 2) hc
  have h₂ := Nat.mul_le_mul_left (n + 2) h
  nlinarith only [h₁, h₂]

omit [CharP K p] in
lemma advance (hc : p * b + n + 2 ≤ c) : degree p b * p < degree p c := by
  apply lt_of_le_of_lt _ (growth hc)
  unfold degree
  rw [add_mul, one_mul]
  exact Nat.add_le_add_left (by nlinarith) _

include ht ht' in
lemma move [IsAlgClosed K] (hc : p * b + n + 2 ≤ c) (hx : ‖x‖ = ‖t‖)
    (he : P.eval x = t ^ (p ^ n)) (hd : P.derivative = X ^ (p ^ 2 * b)) :
    ∃ y : K, (step p c P).eval y = t ^ (p ^ (n + 1)) ∧ ‖x - y‖ < ‖t‖ ^ (n + 2) := by
  let Q := step p c P - C (t ^ (p ^ (n + 1)))
  have hev : Q.eval x = x ^ (degree p c) := by
    unfold Q step
    rw [eval_sub, eval_C, eval_add, eval_pow, he, eval_pow, eval_X, pow_succ p, pow_mul,
      add_sub_cancel_left]
  have hn : Q ≠ 0 := by
    intro h
    have := (norm_pos_iff.mp (ht.trans_eq hx.symm))
    rw [h, eval_zero] at hev
    exact pow_ne_zero _ this hev.symm
  have h : ‖Q.eval x‖ < ‖(taylor x Q).coeff p‖ * (‖t‖ ^ (n + 2)) ^ p := by
    rw [hev, norm_pow, hx]
    unfold Q
    rw [next_taylor, hd, eval_pow, eval_X, norm_pow, norm_pow, hx, ← pow_mul, ← pow_mul, ← pow_add]
    exact pow_right_strictAnti₀ ht ht' (growth hc)
  obtain ⟨y, hy, hy'⟩ := (near_root_iff Q hn x (pow_pos ht (n + 2))).mpr ⟨p, hp.out.pos, h⟩
  exact ⟨y, by simpa [Q, sub_eq_zero] using hy, hy'⟩

end ScottishBookTame.Escape
end
