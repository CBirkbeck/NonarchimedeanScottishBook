module

public import LocalPerfectoid.Questions.Q36.MoveRoot

/-! # A binary choice at every stage of the construction -/

@[expose] public section
noncomputable section
namespace ScottishBookTame.Escape
open Polynomial

variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] {n b c : ℕ} {P : K[X]}
    {x t : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)

include ht ht' in
omit [IsUltrametricDist K] [CharP K p] in
lemma choose_degree (p : ℕ) [Fact p.Prime] (n b : ℕ) (z : K) :
    ∃ c : ℕ, p * b + n + 2 ≤ c ∧ c ≤ p * b + n + 3 ∧ ‖z‖ ≠ ‖t‖ ^ (degree p c) := by
  let m := p * b + n + 2
  by_cases h : ‖z‖ = ‖t‖ ^ (degree p m)
  · refine ⟨m + 1, Nat.le_succ _, le_rfl, ?_⟩
    rw [h]
    apply Ne.symm
    apply ne_of_lt
    apply pow_right_strictAnti₀ ht ht'
    unfold degree
    exact Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self m)
      (pow_pos (Fact.out : p.Prime).pos _))
  exact ⟨m, le_rfl, Nat.le_succ _, h⟩

omit [IsUltrametricDist K] [CharP K p] in
lemma budget (hc : c ≤ p * b + n + 3) (hb : b + n + 4 ≤ 4 * p ^ n) :
    c + (n + 1) + 4 ≤ 4 * p ^ (n + 1) := by
  have h := Nat.mul_le_mul_left p hb
  have h' := Nat.mul_le_mul_right (n + 4) hp.out.two_le
  rw [pow_succ]
  nlinarith only [hc, h, h']

omit [IsUltrametricDist K] [CharP K p] in
lemma degree_le (hb : b + n + 4 ≤ 4 * p ^ n) : degree p b ≤ (p ^ 2 * 4 + 1) * p ^ n := by
  have h := Nat.mul_le_mul_left (p ^ 2) (show b ≤ 4 * p ^ n by omega)
  unfold degree
  nlinarith only [h, pow_pos hp.out.pos n]

include ht ht' in
lemma avoid (a : ℕ → K)
    (h : ∀ i, i < n → ‖t‖ ^ degree p b ≤ ‖P.eval t - (a i) ^ (p ^ n)‖) :
    ∃ c : ℕ, p * b + n + 2 ≤ c ∧ c ≤ p * b + n + 3 ∧
      ∀ i, i < n + 1 → ‖t‖ ^ degree p c ≤ ‖(step p c P).eval t - (a i) ^ (p ^ (n + 1))‖ := by
  obtain ⟨c, hc, hc', hne⟩ := choose_degree ht ht' p n b ((P.eval t - (a n) ^ (p ^ n)) ^ p)
  refine ⟨c, hc, hc', ?_⟩
  intro i hi
  have hne' : ‖(P.eval t - (a i) ^ (p ^ n)) ^ p‖ ≠ ‖t ^ (degree p c)‖ := by
    rw [norm_pow t]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [norm_pow]
      exact (lt_of_lt_of_le ((pow_right_strictAnti₀ ht ht') (advance hc))
        ((pow_mul ‖t‖ (degree p b) p).le.trans (pow_le_pow_left₀ (pow_nonneg ht.le _)
          (h i hlt) p))).ne'
    exact hne
  rw [step, eval_add, eval_pow, eval_pow, eval_X, add_sub_right_comm, pow_succ p,
    pow_mul (a i), ← sub_pow_char, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne',
    norm_pow t]
  exact le_max_right _ _

end ScottishBookTame.Escape
end
