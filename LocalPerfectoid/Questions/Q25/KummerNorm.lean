module

public import LocalPerfectoid.Questions.Q25.UnitBasis
public import Mathlib.Data.Nat.Choose.Dvd

/-! # Ultrametric estimates at the Kummer threshold -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable.Kummer

open Function Finset IsUltrametricDist

variable {L : Type} [NormedField L] [IsUltrametricDist L] (p : ℕ) [hp : Fact p.Prime]

local notation "P" => ‖(p : L)‖

theorem norm_sub (x y : L) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa only [norm_neg] using norm_add_le_max x (-y)

theorem sub_trans {x y z : L} : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le_max (x - y) (y - z)

theorem sum_bounds {I : Type} (s : Finset I) (a : I → L) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ r) : ‖∑ i ∈ s, a i‖ ≤ r :=
  norm_sum_le_of_forall_le_of_nonneg hr ha

theorem choose_small {k : ℕ} (hk : k ≠ 0) (hkp : k < p) :
    ‖(p.choose k : L)‖ ≤ P := by
  obtain ⟨d, hd⟩ := hp.out.dvd_choose_self hk hkp
  rw [hd, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one L d)

theorem linear_error {x : L} (hx : ‖x‖ ≤ 1) :
    ‖((1 + x) ^ p - 1) - (x ^ p + (p : L) * x)‖ ≤ P * ‖x‖ ^ 2 := by
  let f (k : ℕ) := x ^ k * (p.choose k : L)
  let s := ((range p).erase 0).erase 1
  have hh : (1 + x) ^ p = ∑ i ∈ range (p + 1), f i := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, f]
  have hp' := hp.out.one_lt
  have hs : (1 + x) ^ p = 1 + (p : L) * x + (∑ i ∈ s, f i) + x ^ p := by
    rw [hh, sum_range_succ, ← add_sum_erase _ _ (mem_range.mpr (show 0 < p by omega)),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨one_ne_zero, mem_range.mpr hp'⟩)]
    simp only [s, f, pow_zero, pow_one, Nat.choose_self, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one, mul_one]
    ring
  rw [hs, show 1 + (p : L) * x + (∑ i ∈ s, f i) + x ^ p - 1 - (x ^ p + (p : L) * x) = ∑ i ∈ s,
    f i by ring]
  apply sum_bounds _ _ (mul_nonneg (norm_nonneg _) (sq_nonneg _))
  intro i hi
  obtain ⟨hi1, h'⟩ := mem_erase.mp hi
  obtain ⟨hi0, h''⟩ := mem_erase.mp h'
  unfold f
  rw [norm_mul, norm_pow, mul_comm]
  exact mul_le_mul (choose_small p hi0 (mem_range.mp h''))
    (pow_le_pow_of_le_one (norm_nonneg _) hx (by omega)) (by positivity) (norm_nonneg _)

theorem frob_add {x y : L} {α : ℝ} (hx : ‖x‖ ≤ α) (hy : ‖y‖ ≤ α) :
    ‖(x + y) ^ p - (x ^ p + y ^ p)‖ ≤ P * α ^ p := by
  let f (k : ℕ) := x ^ k * y ^ (p - k) * (p.choose k : L)
  let s := (range p).erase 0
  have hα := (norm_nonneg _).trans hx
  have hs : (x + y) ^ p = y ^ p + (∑ i ∈ s, f i) + x ^ p := by
    rw [add_pow, sum_range_succ, ← add_sum_erase _ _ (mem_range.mpr hp.out.pos)]
    simp only [s, f, pow_zero, Nat.sub_zero, Nat.sub_self, Nat.choose_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one, one_mul]
  rw [hs, show y ^ p + (∑ i ∈ s, f i) + x ^ p - (x ^ p + y ^ p) = ∑ i ∈ s, f i by ring]
  apply sum_bounds _ _ (mul_nonneg (norm_nonneg _) (pow_nonneg hα _))
  intro i hi
  obtain ⟨hi0, h'⟩ := mem_erase.mp hi
  have hl := mem_range.mp h'
  unfold f
  rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_comm]
  refine mul_le_mul (choose_small p hi0 hl) ?_ (by positivity) (norm_nonneg _)
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx i)
    (pow_le_pow_left₀ (norm_nonneg _) hy (p - i)) (by positivity) (by positivity)).trans_eq
      (by rw [← pow_add, Nat.add_sub_of_le hl.le])

theorem frob_sub {x y : L} {α : ℝ} (hx : ‖x‖ ≤ α) (hy : ‖y‖ ≤ α) :
    ‖(x - y) ^ p - (x ^ p - y ^ p)‖ ≤ P * α ^ p := by
  have h := frob_add p ((norm_sub x y).trans (max_le hx hy)) hy
  rw [sub_add_cancel] at h
  rw [norm_sub_rev, show x ^ p - y ^ p - (x - y) ^ p = x ^ p - ((x - y) ^ p + y ^ p) by ring]
  exact h

theorem frob_sum {I : Type} (s : Finset I) (a : I → L) {α : ℝ} (hα : 0 ≤ α)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ α) :
    ‖(∑ i ∈ s, a i) ^ p - (∑ i ∈ s, (a i) ^ p)‖ ≤ P * α ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, zero_pow hp.out.ne_zero, sub_zero, norm_zero]; positivity
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, ‖a j‖ ≤ α := fun j hj ↦ ha j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi]
    exact (sub_trans (y := (a i) ^ p + (∑ j ∈ s, a j) ^ p)).trans
      (max_le (frob_add p (ha i (mem_insert_self _ _)) (sum_bounds _ _ hα hs))
        (by rw [add_sub_add_left_eq_sub]; exact ih hs))

end ScottishTwentyFive.Eventual.Stable.Kummer
end
