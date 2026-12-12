module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

public section

open Filter Topology

namespace ScottishBookTame

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- Partial sums of the series with exponents `4^i + p^(-i)`. No choice of a
real-valued power function is required: the next term is a root in the field.
The nonarchimedean norm of the remainder equals that of its first term. -/
theorem exists_series (p : ℕ) [Fact p.Prime] (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) :
    ∃ (x : K) (s : ℕ → K), s 0 = t ∧
      (∀ n, (s (n+1) - s n) ^ (p^(n+1)) = t ^ (4^(n+1) * p^(n+1) + 1)) ∧
      Tendsto s atTop (𝓝 x) ∧ (∀ n, ‖x - s n‖ = ‖s (n+1) - s n‖) ∧ ‖x‖ = ‖t‖ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  choose d hd using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq
    (t ^ (4^(n+1) * p^(n+1) + 1)) (Nat.pow_pos hp : 0 < p^(n+1))
  have upper (n : ℕ) : ‖d n‖ < ‖t‖ ^ (4^(n+1)) := by
    apply lt_of_pow_lt_pow_left₀ (p^(n+1)) (pow_nonneg ht.le _)
    rw [← norm_pow, hd, norm_pow, ← pow_mul, pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos ht _) ht'
  have lower (n : ℕ) : ‖t‖ ^ (4^(n+1) + 1) ≤ ‖d n‖ := by
    apply le_of_pow_le_pow_left₀ (Nat.pow_pos hp : 0 < p^(n+1)).ne' (norm_nonneg _)
    rw [← norm_pow (d n), hd, norm_pow, ← pow_mul, Nat.add_mul, Nat.one_mul]
    exact pow_le_pow_of_le_one ht.le ht'.le (Nat.add_le_add_left (Nat.pow_pos hp) _)
  have dec {n m : ℕ} (h : n < m) : ‖d m‖ < ‖d n‖ :=
    (upper m).trans_le ((pow_le_pow_of_le_one ht.le ht'.le
      (Nat.pow_lt_pow_right (by decide : 1 < 4) (Nat.succ_lt_succ h))).trans (lower n))
  let s : ℕ → K := fun n => t + ∑ i ∈ Finset.range n, d i
  have hs0 : s 0 = t := by simp [s]
  have step (n : ℕ) : s (n+1) - s n = d n := by
    simp only [s, Finset.sum_range_succ, ← add_assoc, add_sub_cancel_left]
  have hseq : CauchySeq s := by
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    simp only [step]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht') (fun n => norm_nonneg _) ?_
    intro n
    exact (upper n).le.trans (pow_le_pow_of_le_one ht.le ht'.le
      ((Nat.le_succ n).trans (Nat.lt_pow_self (by decide : 1 < 4)).le))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hseq
  have tail (n : ℕ) : ‖x - s n‖ = ‖d n‖ := by
    refine tendsto_nhds_unique_of_eventuallyEq (hx.sub_const (s n)).norm
      tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    change ‖s m - s n‖ = ‖d n‖
    induction m, hm using Nat.le_induction with
    | base => rw [step]
    | succ m hm ih =>
      have hlt : ‖s (m+1) - s m‖ < ‖s m - s n‖ := by
        rw [step, ih]
        exact dec hm
      rw [IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub _ _ _ hlt.ne,
        max_eq_right hlt.le, ih]
  refine ⟨x, s, hs0, fun n => by rw [step, hd], hx, fun n => by rw [step, tail], ?_⟩
  have hsmall : ‖x - t‖ < ‖t‖ := by
    rw [← hs0, tail, hs0]
    exact (upper 0).trans_le (by
      simpa only [pow_one] using pow_le_pow_of_le_one ht.le ht'.le (by decide : 1 ≤ 4^(0+1)))
  simpa only [sub_add_cancel, max_eq_right hsmall.le] using
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsmall.ne

end ScottishBookTame
