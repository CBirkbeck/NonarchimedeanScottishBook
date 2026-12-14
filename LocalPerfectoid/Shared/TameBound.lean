module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Nat.Prime.Basic

public section

namespace ScottishBookTame

variable {K : Type*} [NormedField K]

/-- Bounding the ratio of the residual and the derivative for the truncation
at index `n+1`. The next omitted term is small enough even after this division. -/
theorem ratio_bound (p : ℕ) [Fact p.Prime] (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (x : K) (s : ℕ → K)
    (hs : ∀ n, (s (n+1) - s n) ^ (p^(n+1)) = t ^ (4^(n+1) * p^(n+1) + 1))
    (hn : ∀ n, ‖x - s n‖ = ‖s (n+1) - s n‖) (n : ℕ) :
    ‖s (n+1) - x‖ ^ (p^(n+1)) / ‖t‖ ^ (4^(n+1) * p^(n+1)) ≤ ‖t‖ ^ n := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hnext : ‖s (n+1) - x‖ ≤ ‖t‖ ^ (4^(n+1+1)) := by
    rw [norm_sub_rev, hn]
    apply le_of_pow_le_pow_left₀ (Nat.pow_pos hp : 0 < p^(n+1+1)).ne' (pow_nonneg ht.le _)
    rw [← norm_pow, hs, norm_pow, ← pow_mul]
    exact pow_le_pow_of_le_one ht.le ht'.le (Nat.le_succ _)
  have hsize : n ≤ 4^(n+1) * p^(n+1) :=
    ((Nat.le_succ n).trans (Nat.lt_pow_self (by decide : 1 < 4)).le).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
  rw [div_le_iff₀ (pow_pos ht _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnext _).trans ?_
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_of_le_one ht.le ht'.le
  rw [pow_succ 4 (n+1), Nat.mul_right_comm (4^(n+1)) 4]
  omega

end ScottishBookTame
