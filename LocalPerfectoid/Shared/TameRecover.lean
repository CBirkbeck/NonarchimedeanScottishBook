module

public import LocalPerfectoid.Shared.TameRoot
public import LocalPerfectoid.Shared.TameBound
public import LocalPerfectoid.Shared.TameRange
public import LocalPerfectoid.Shared.TameTrans

@[expose] public section

/-! # Inverting the sparse series

The polynomial Bₙ evaluated at the parameter equals the pⁿ-th power of the
n-th partial sum. In Bₙ₊₁ only the newest monomial contributes to the derivative.
-/
open Polynomial Filter Topology
noncomputable section
namespace ScottishBookTame

variable {K : Type} [NormedField K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

def truncation (p : ℕ) : ℕ → K[X]
  | 0 => X
  | n+1 => (truncation p n)^p + X^(4^(n+1)*p^(n+1)+1)

variable (t : K) (s : ℕ → K) (hzero : s 0 = t)
    (hs : ∀ n, (s (n+1) - s n) ^ (p^(n+1)) = t ^ (4^(n+1) * p^(n+1) + 1))

include hzero hs in
theorem eval_truncation (n : ℕ) :
    (truncation p n).eval t = s n ^ (p^n) := by
  induction n with
  | zero => simp [truncation, hzero]
  | succ n ih =>
    rw [truncation, eval_add, eval_pow, ih, eval_pow, eval_X, ← hs, sub_pow_char_pow,
      ← pow_mul, ← pow_succ, add_sub_cancel]

omit [Fact p.Prime] in
theorem eval_derivative_truncation (n : ℕ) :
    (truncation p (n+1)).derivative.eval t = t ^ (4^(n+1)*p^(n+1)) := by
  rw [truncation, derivative_add, derivative_pow, derivative_X_pow]
  simp

omit [Fact p.Prime] [CharP K p] in
theorem map_truncation (H : Subfield K) (n : ℕ) :
    (truncation p n).map H.subtype = (truncation p n : K[X]) := by
  induction n with
  | zero => simp [truncation]
  | succ n ih => simp [truncation, ih]

omit [Fact p.Prime] in
theorem root_in_subfield (H : Subfield K) [IsAlgClosed H] (x : K) (hx : x ∈ H)
    (n : ℕ) (b : K) (hb : (truncation p (n+1) - C (x ^ (p^(n+1)))).eval b = 0)
    (ht : t ≠ 0) : b ∈ H := by
  let P : H[X] := truncation p (n+1) - C ((⟨x, hx⟩ : H) ^ (p^(n+1)))
  have hm : P.map H.subtype = truncation p (n+1) - C (x ^ (p^(n+1))) := by
    simp [P, map_truncation]
  have hP : P ≠ 0 := by
    intro h
    have hh : ((P.map H.subtype).derivative.eval t) ≠ 0 := by
      rw [hm, derivative_sub, derivative_C, sub_zero, eval_derivative_truncation]
      exact pow_ne_zero _ ht
    simp [h] at hh
  obtain ⟨a, ha⟩ := (IsAlgClosed.splits P).mem_range_of_isRoot hP
    (i := H.subtype) (x := b) (by rw [IsRoot, hm]; exact hb)
  exact ha ▸ a.property

variable [IsUltrametricDist K] [IsAlgClosed K]

include hzero hs in
theorem recover_parameter (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (x : K) (hn : ∀ n, ‖x - s n‖ = ‖s (n+1) - s n‖)
    (H : Subfield K) [IsAlgClosed H] (hc : IsClosed (H : Set K)) (hx : x ∈ H) :
    t ∈ H := by
  have hnz := norm_pos_iff.mp ht
  apply hc.closure_subset_iff.mpr (Set.Subset.rfl : (H : Set K) ⊆ H)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hh⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht').eventually
    (gt_mem_nhds hε)).exists
  let P : K[X] := truncation p (n+1) - C (x ^ (p^(n+1)))
  have hP : P.derivative.eval t = t ^ (4^(n+1)*p^(n+1)) := by
    unfold P
    rw [derivative_sub, derivative_C, sub_zero, eval_derivative_truncation]
  obtain ⟨b, hb, hdist⟩ := near_root P t (by rw [hP]; exact pow_ne_zero _ hnz)
  refine ⟨b, root_in_subfield p t H x hx n b hb hnz, ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt hdist
  have hev : P.eval t = (s (n+1) - x) ^ (p^(n+1)) := by
    simp only [P, eval_sub, eval_C, eval_truncation p t s hzero hs, sub_pow_char_pow]
  rw [hev, norm_pow, hP, norm_pow]
  exact (ratio_bound p t ht ht' x s hs hn n).trans_lt hh

end ScottishBookTame
