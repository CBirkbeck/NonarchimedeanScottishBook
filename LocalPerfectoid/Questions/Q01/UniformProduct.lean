module

public import LocalPerfectoid.Questions.Q01.UniformFactor
public import LocalPerfectoid.Questions.Q01.UniformPerturb

@[expose] public section

/-!
# Rigidity of complete maximum metrics on fields

For a field element f with minimum value m stable under small perturbations,
use the factors constructed in UniformFactor with exponents 4^n. Write
r = |f| / m at a point. The quantity r^(4^n) is either at most 3/2, making
the nth factor contract by 3/4, or greater than 4, making the factor close
to 1, except at one possible intermediate index.

This gives a uniform bound 64 (3/4)^N on successive differences of partial
products beyond index 2N. Completeness then provides a limit of value 0 at a
minimizing point and of value 1 at a high point. A field rules this out.
-/

open Filter Topology Finset

namespace ScottishBookUniform

variable {A : Type*} {ι : Type*} [Field A]

private theorem fourth_jump {r : ℝ} (hr : 1 ≤ r) {j n : ℕ} (h : j < n)
    (hj : 3/2 < r ^ (4^j)) : 4 < r ^ (4^n) := by
  calc
    (4 : ℝ) < (3/2 : ℝ) ^ 4 := by norm_num
    _ ≤ (r ^ (4 ^ j)) ^ 4 := pow_le_pow_left₀ (by norm_num) hj.le _
    _ = r ^ (4 ^ (j + 1)) := by rw [← pow_mul, pow_succ 4 j]
    _ ≤ r ^ (4 ^ n) := pow_le_pow_right₀ hr (Nat.pow_le_pow_right (by decide) h)

private theorem small_prod (v : MulRingSeminorm A) (x : ℕ → A) (n : ℕ)
    (h : ∀ k < n, v (x k) ≤ 3/4) :
    v (∏ k ∈ range n, x k) ≤ (3/4) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, map_mul, pow_succ]
    exact mul_le_mul (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) (h n n.lt_succ_self)
      (apply_nonneg _ _) (pow_nonneg (by norm_num) _)

private theorem prod_bound (v : MulRingSeminorm A) (x : ℕ → A) (r : ℝ) (hr : 1 ≤ r)
    (hb : ∀ j, v (x j) ≤ 8)
    (hs : ∀ j, r ^ (4 ^ j) ≤ 3/2 → v (x j) ≤ 3/4)
    (hl : ∀ j, 4 < r ^ (4 ^ j) → v (x j) = 1)
    (N n : ℕ) (hN : ∀ k < N, r ^ (4 ^ k) ≤ 3/2) (hn : N ≤ n) :
    v (∏ k ∈ range n, x k) ≤ 8 * (3/4) ^ N := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact (small_prod v x N fun k hk ↦ hs k (hN k hk)).trans
      (le_mul_of_one_le_left (pow_nonneg (by norm_num) _) (by norm_num))
  | succ n hn ih =>
    rw [prod_range_succ, map_mul]
    rcases le_or_gt (r ^ (4 ^ n)) 4 with h|h
    · have hsmall : ∀ k < n, v (x k) ≤ 3/4 :=
        fun k hk ↦ hs k (le_of_not_gt fun h' ↦ h.not_gt (fourth_jump hr hk h'))
      rw [mul_comm]
      exact mul_le_mul (hb n)
        ((small_prod v x n hsmall).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn))
        (apply_nonneg _ _) (by norm_num)
    · rwa [hl n h, mul_one]

private theorem far_bound {r : ℝ} (hr : 1 ≤ r) {N n : ℕ}
    (hn : N + N + 1 ≤ n) (h : 3/2 < r ^ (4 ^ N)) :
    4 / (r ^ (4 ^ n)) ≤ 8 * (3/4) ^ N := by
  have hexp : (3/2 : ℝ)^N ≤ r ^ (4 ^ n) := by
    calc
      (3/2 : ℝ)^N ≤ (r ^ (4 ^ N)) ^ N := pow_le_pow_left₀ (by norm_num) h.le _
      _ ≤ (r ^ (4 ^ N)) ^ (4 ^ N) := pow_le_pow_right₀ (by linarith)
        (Nat.lt_pow_self (by decide)).le
      _ = r ^ (4 ^ (N + N)) := by rw [← pow_mul, pow_add]
      _ ≤ r ^ (4 ^ n) := pow_le_pow_right₀ hr
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le hn))
  refine (div_le_div_of_nonneg_left (by norm_num)
    (pow_pos (show (0 : ℝ) < 3/2 by norm_num) N) hexp).trans ?_
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) N)
    (pow_nonneg (by norm_num) N) (by norm_num)

private theorem step_bound (v : MulRingSeminorm A) (x : ℕ → A) (r : ℝ) (hr : 1 ≤ r)
    (hx : ∀ j : ℕ, v (x j) ≤ 8 ∧ v (x j - 1) ≤ 8 ∧
      (r ^ (4 ^ j) ≤ 3/2 → v (x j) ≤ 3/4) ∧
      (4 < r ^ (4 ^ j) → v (x j) = 1 ∧ v (x j - 1) ≤ 4 / r ^ (4 ^ j)))
    (N n : ℕ) (hn : N + N + 1 ≤ n) :
    v ((∏ k ∈ range (n+1), x k) - ∏ k ∈ range n, x k) ≤ 64 * (3/4) ^ N := by
  have hb := prod_bound v x r hr (fun j ↦ (hx j).1)
    (fun j ↦ (hx j).2.2.1) (fun j hj ↦ ((hx j).2.2.2 hj).1)
  rw [prod_range_succ, ← mul_sub_one, map_mul, show (64 : ℝ) = 8 * 8 by norm_num,
      mul_assoc]
  have hn' : N < n := lt_of_le_of_lt (Nat.le_add_right _ _) hn
  rcases le_or_gt (r ^ (4 ^ N)) (3/2) with h|h
  · have hsmall : ∀ k < N, r ^ (4 ^ k) ≤ 3/2 := fun k hk ↦
      (pow_le_pow_right₀ hr (Nat.pow_le_pow_right (by decide) hk.le)).trans h
    rw [mul_comm (v _)]
    exact mul_le_mul (hx n).2.1 (hb N n hsmall hn'.le) (apply_nonneg _ _) (by norm_num)
  · have hprod : v (∏ k ∈ range n, x k) ≤ 8 := by
      simpa using hb 0 n (by simp) (Nat.zero_le _)
    have hlast := ((hx n).2.2.2 (fourth_jump hr hn' h)).2.trans (far_bound hr hn h)
    exact mul_le_mul hprod hlast (apply_nonneg _ _) (by norm_num)

private theorem decay : Tendsto (fun n : ℕ ↦ (3/4 : ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable [MetricSpace A] [CompleteSpace A]
    (v : ι → MulRingSeminorm A) (hna : ∀ i, IsNonarchimedean (v i))
    (hd : ∀ a b : A, IsGreatest (Set.range (fun i ↦ v i (a - b))) (dist a b))

include hna hd in
private theorem limit_prod (x : ℕ → A) (r : ι → ℝ) (hr : ∀ i, 1 ≤ r i)
    (hx : ∀ j : ℕ, ∀ i, v i (x j) ≤ 8 ∧ v i (x j - 1) ≤ 8 ∧
      (r i ^ (4 ^ j) ≤ 3/2 → v i (x j) ≤ 3/4) ∧
      (4 < r i ^ (4 ^ j) → v i (x j) = 1 ∧ v i (x j - 1) ≤ 4 / r i ^ (4 ^ j))) :
    ∃ z : A, Tendsto (fun n ↦ ∏ k ∈ range n, x k) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hdec := decay.const_mul 64
  rw [mul_zero] at hdec
  obtain ⟨N, hN⟩ := (hdec.eventually_lt_const hε).exists
  let u := fun n : ℕ ↦ ∏ k ∈ range n, x k
  let M := N + N + 1
  refine ⟨M, ?_⟩
  intro n hn
  obtain ⟨i, hi⟩ := (hd (u n) (u M)).1
  rw [← hi]
  clear hi
  change v i (u n - u M) < ε
  induction n, hn using Nat.le_induction with
  | base => simpa using hε
  | succ n hn ih =>
    have hstep : v i (u (n+1) - u n) < ε :=
      (step_bound (v i) x (r i) (hr i) (fun j ↦ hx j i) N n hn).trans_lt hN
    rw [← sub_add_sub_cancel (u (n+1)) (u n) (u M)]
    exact (hna i _ _).trans_lt (max_lt hstep ih)

include hna hd in
private theorem impossible_prod (x : ℕ → A) (r : ι → ℝ) (hr : ∀ i, 1 ≤ r i)
    (hx : ∀ j : ℕ, ∀ i, v i (x j) ≤ 8 ∧ v i (x j - 1) ≤ 8 ∧
      (r i ^ (4 ^ j) ≤ 3/2 → v i (x j) ≤ 3/4) ∧
      (4 < r i ^ (4 ^ j) → v i (x j) = 1 ∧ v i (x j - 1) ≤ 4 / r i ^ (4 ^ j)))
    (l h : ι) (hl : r l = 1) (hh : 4 < r h) : False := by
  let u := fun n : ℕ ↦ ∏ k ∈ range n, x k
  obtain ⟨z, hz⟩ := limit_prod v hna hd x r hr hx
  have hhi (n : ℕ) : v h (u n) = 1 := by
    unfold u
    rw [map_prod]
    refine prod_eq_one fun k _ ↦ ((hx k h).2.2.2 ?_).1
    exact hh.trans_le (le_self_pow₀ (hr h) (pow_ne_zero _ (by decide)))
  have hnz : z ≠ 0 := by
    intro he
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hz 1 one_pos).exists
    have hh' : v h (u n - z) < 1 := ((hd (u n) z).2 (Set.mem_range_self h)).trans_lt hn
    rw [he, sub_zero, hhi] at hh'
    exact (lt_irrefl _) hh'
  have hlz : 0 < v l z :=
    lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm (mt (map_eq_zero (v l)).mp hnz))
  have hsmall (k : ℕ) : v l (x k) ≤ 3/4 :=
    (hx k l).2.2.1 (by rw [hl, one_pow]; norm_num)
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendsto_nhds.mp hz _ hlz).and
    (decay.eventually_lt_const hlz)).exists
  have ha : v l (z - u n) < v l z := by
    rw [dist_comm] at hn
    exact ((hd z (u n)).2 (Set.mem_range_self l)).trans_lt hn
  have hb : v l (u n) < v l z :=
    (small_prod _ _ n fun k _ ↦ hsmall k).trans_lt hn'
  have hc := (hna l _ _).trans_lt (max_lt ha hb)
  rw [sub_add_cancel] at hc
  exact (lt_irrefl _) hc

include hna hd in
/-- A family of nonarchimedean absolute values with a common scalar of norm two
and a complete maximum metric is constant. -/
theorem rigidity (π : A) (hπ : ∀ i, v i π = 2) (i j : ι) (a : A) : v i a = v j a := by
  suffices h : ∀ k l, v k a < v l a → False from le_antisymm
    (le_of_not_gt (h j i)) (le_of_not_gt (h i j))
  intro k l hk
  obtain ⟨f, m, s, t, hm, hs, hl, ht, hg⟩ := perturb v hna hd k l a hk
  choose x hx using factors v hna π hπ f m hm hl hg
  exact impossible_prod v hna hd x (fun i ↦ v i f / m)
    (fun i ↦ (one_le_div hm).mpr (hl i)) hx s t (by rw [hs, div_self hm.ne'])
    ((lt_div_iff₀ hm).mpr ht)

end ScottishBookUniform
