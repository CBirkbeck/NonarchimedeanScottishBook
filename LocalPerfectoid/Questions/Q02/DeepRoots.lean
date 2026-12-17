module

public import LocalPerfectoid.Questions.Q02.Projection

/-!
# Recovering a tower from approximations modulo p

An approximation in a closed subring to every sufficiently deep root,
at the single fixed precision |p|, gives membership of the whole tower.
The approximants themselves need not be compatible.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry

open IsUltrametricDist Filter Topology
variable {D : Type*} [NormedCommRing D] [NormOneClass D] [IsUltrametricDist D]
  {p : ℕ}

theorem contract_pow (hp : p.Prime) (hs : ‖(p : D)‖ < 1) {x y : D}
    (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ ≤ ‖(p : D)‖) :
    ‖x ^ p - y ^ p‖ ≤ ‖(p : D)‖ * ‖x - y‖ := by
  have hu := h.trans hs.le
  apply triangle (y := (x - y) ^ p + y ^ p)
  · have he := binomial hp hu hy
    rw [sub_add_cancel] at he
    exact he.trans (mul_le_of_le_one_right (by positivity) hy)
  · rw [add_sub_cancel_right]
    apply (_root_.norm_pow_le _ _).trans
    apply (pow_le_pow_of_le_one (norm_nonneg _) hu hp.two_le).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem contract_iterate (hp : p.Prime) (hs : ‖(p : D)‖ < 1) {x y : D}
    (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ ≤ ‖(p : D)‖) (n : ℕ) :
    ‖x ^ (p ^ n) - y ^ (p ^ n)‖ ≤ ‖(p : D)‖ ^ (n + 1) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ p, pow_mul, pow_mul, pow_succ' _ (n + 1)]
    have hu : ‖y ^ (p ^ n)‖ ≤ 1 :=
      (_root_.norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hy)
    have he := ih.trans (pow_le_of_le_one (norm_nonneg _) hs.le (Nat.succ_ne_zero _))
    exact (contract_pow hp hs hu he).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

omit [NormOneClass D] [IsUltrametricDist D] in
theorem tower_power {x : ℕ → D} (hx : ∀ i, x (i + 1) ^ p = x i) (j n : ℕ) :
    x (j + n) ^ (p ^ n) = x j := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, pow_succ', pow_mul, hx, ih]

theorem tower_mem (hp : p.Prime) (hs : ‖(p : D)‖ < 1)
    {R : Subring D} (hR : IsClosed (R : Set D)) {x : ℕ → D}
    (hpow : ∀ i, x (i + 1) ^ p = x i) (hn : ∀ i, ‖x i‖ ≤ 1)
    (ha : ∀ i, ∃ y ∈ R, ‖y - x i‖ ≤ ‖(p : D)‖) (j : ℕ) : x j ∈ R := by
  apply hR.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hε hs
  obtain ⟨y, hy, h⟩ := ha (j + n)
  refine ⟨y ^ (p ^ n), R.pow_mem hy _, ?_⟩
  have he := contract_iterate hp hs (hn _) h n
  rw [tower_power hpow] at he
  rw [dist_comm, dist_eq_norm]
  exact he.trans_lt ((pow_le_pow_of_le_one (norm_nonneg _) hs.le (Nat.le_succ n)).trans_lt hn')

omit [NormOneClass D] in
/-- Solve a congruence by finite iteration. For each fixed level the
contraction constant may be arbitrarily close to one. -/
theorem approx_fixed (R : Subring D) (F : D → D) (x : D)
    (hx : ‖x‖ ≤ 1) (hm : ∀ y ∈ R, F y ∈ R)
    {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hc' : c < 1)
    (he : ‖F x - x‖ ≤ r)
    (hl : ∀ y, ‖y‖ ≤ 1 → ‖F y - F x‖ ≤ c * ‖y - x‖)
    (hu : ∀ y, ‖y‖ ≤ 1 → ‖F y‖ ≤ 1) :
    ∃ y ∈ R, ‖y - x‖ ≤ r := by
  have h (n : ℕ) : ∃ y ∈ R, ‖y‖ ≤ 1 ∧ ‖y - x‖ ≤ max r (c ^ n) := by
    induction n with
    | zero =>
      refine ⟨0, R.zero_mem, by simp, ?_⟩
      rw [zero_sub, norm_neg, pow_zero]
      exact hx.trans (le_max_right _ _)
    | succ n ih =>
      obtain ⟨y, hy, hn, hyx⟩ := ih
      refine ⟨F y, hm y hy, hu y hn, triangle (y := F x) ?_ (he.trans (le_max_left _ _))⟩
      apply (hl y hn).trans
      apply (mul_le_mul_of_nonneg_left hyx hc).trans
      rw [mul_max_of_nonneg _ _ hc, pow_succ']
      exact max_le_max (mul_le_of_le_one_left hr.le hc'.le) le_rfl
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hc'
  obtain ⟨y, hy, -, he'⟩ := h n
  exact ⟨y, hy, he'.trans (max_le le_rfl hn.le)⟩

end ScottishBook.Question02.Carry
end
