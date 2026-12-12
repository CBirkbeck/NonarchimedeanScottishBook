module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A perturbation with controlled inverse in a uniform field

Starting with two distinct bounded multiplicative seminorms we separate their
values by taking powers. A geometric descent then finds a point where small
perturbations cannot lower the minimum norm too much.
-/

open Filter Topology

namespace ScottishBookUniform

variable {A : Type*} {ι : Type*} [Field A] [MetricSpace A] [CompleteSpace A]
    (v : ι → MulRingSeminorm A) (hna : ∀ i, IsNonarchimedean (v i))
    (hd : ∀ a b : A, IsGreatest (Set.range (fun i ↦ v i (a - b))) (dist a b))

omit [MetricSpace A] [CompleteSpace A] in
private theorem positive_value {a : A} (ha : a ≠ 0) (k : ι) : 0 < v k a :=
  lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm (mt (map_eq_zero (v k)).mp ha))

include hd in
omit [CompleteSpace A] in
private theorem exists_min_value (f : A) : ∃ l, ∀ k, v l f ≤ v k f := by
  have h := hd f⁻¹ 0
  simp only [sub_zero] at h
  obtain ⟨l, hl⟩ := h.1
  refine ⟨l, fun k => ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  have hle : v k f⁻¹ ≤ v l f⁻¹ := (h.2 (Set.mem_range_self k)).trans_eq hl.symm
  rw [map_inv₀, map_inv₀] at hle
  exact (inv_le_inv₀ (positive_value v hf k) (positive_value v hf l)).mp hle

include hna hd in
/-- Some element has two well-separated values and keeps a positive lower
bound on all values throughout the closed ball of radius four times its minimum. -/
theorem perturb (i j : ι) (a : A) (hne : v i a < v j a) :
    ∃ (f : A) (m : ℝ) (l h : ι), 0 < m ∧ v l f = m ∧
      (∀ k, m ≤ v k f) ∧ 4 * m < v h f ∧
      ∀ g : A, (∀ k, v k (g - f) ≤ 4 * m) → ∀ k, m / 2 ≤ v k g := by
  choose l hl using exists_min_value v hd
  let m : A → ℝ := fun f => v (l f) f
  let S := {f : A // 4 * m f < v j f}
  have mpos (f : S) : 0 < m f.val := by
    apply positive_value v _ (l f.val)
    intro h
    have hh := f.property
    rw [h] at hh
    simp [m] at hh
  have ha : a ≠ 0 := by
    intro h
    simp [h] at hne
  have hai := positive_value v ha i
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 : ℝ) ((one_lt_div hai).mpr hne)
  rw [div_pow, lt_div_iff₀ (pow_pos hai n), ← map_pow, ← map_pow] at hn
  let start : S := ⟨a ^ n, (mul_le_mul_of_nonneg_left (hl _ i) (by norm_num : (0 : ℝ) ≤ 4)).trans_lt hn⟩
  by_contra hbad
  have descent (f : S) :
      ∃ g : S, dist f.val g.val ≤ 4 * m f.val ∧ m g.val < m f.val / 2 ∧
        v j g.val = v j f.val := by
    have hf : ¬ (∀ g : A, (∀ k, v k (g - f.val) ≤ 4 * m f.val) →
        ∀ k, m f.val / 2 ≤ v k g) :=
      fun h => hbad ⟨f.val, m f.val, l f.val, j, mpos f, rfl, hl _, f.property, h⟩
    push Not at hf
    obtain ⟨g, hg, k, hk⟩ := hf
    have hv : v j g = v j f.val := by
      simpa only [sub_add_cancel] using
        (hna j).add_eq_right_of_lt (map_neg_eq_map _) ((hg j).trans_lt f.property)
    have hmg : m g < m f.val / 2 := (hl g k).trans_lt hk
    have hgS : 4 * m g < v j g := by
      rw [hv]
      exact lt_trans (by linarith [mpos f] : 4 * m g < 4 * m f.val) f.property
    refine ⟨⟨g, hgS⟩, ?_, hmg, hv⟩
    rw [dist_comm]
    obtain ⟨s, hs⟩ := (hd g f.val).1
    exact hs ▸ hg s
  choose step hstep using descent
  let s : ℕ → S := fun q => step^[q] start
  have hs (q : ℕ) : s (q + 1) = step (s q) := Function.iterate_succ_apply' _ _ _
  have hgeom (q : ℕ) : m (s q).val ≤ m start.val * (1 / 2) ^ q := by
    induction q with
    | zero => rw [pow_zero, mul_one]; exact le_rfl
    | succ q ih =>
      rw [hs, pow_succ, ← mul_assoc]
      exact (hstep (s q)).2.1.le.trans (by linarith)
  have high (q : ℕ) : v j (s q).val = v j start.val := by
    induction q with
    | zero => rfl
    | succ q ih => rw [hs, (hstep (s q)).2.2, ih]
  have hC : CauchySeq (fun q => (s q).val) := by
    apply cauchySeq_of_le_geometric (1 / 2) (4 * m start.val) one_half_lt_one
    intro q
    rw [hs, mul_assoc]
    exact (hstep (s q)).1.trans (mul_le_mul_of_nonneg_left (hgeom q) (by norm_num))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  have hx0 : x ≠ 0 := by
    intro h
    have hj : 0 < v j start.val := (mul_pos (by norm_num) (mpos start)).trans start.property
    obtain ⟨q, hq⟩ := (Metric.tendsto_nhds.mp hx _ hj).exists
    rw [h] at hq
    have hle : v j ((s q).val - 0) ≤ dist (s q).val 0 := (hd _ _).2 (Set.mem_range_self j)
    rw [sub_zero, high] at hle
    exact hle.not_gt hq
  have hm : 0 < m x := positive_value v hx0 _
  have ht : Tendsto (fun q : ℕ => m start.val * (1/2)^q) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) one_half_lt_one).const_mul (m start.val)
  obtain ⟨q, hq, hq'⟩ := ((Metric.tendsto_nhds.mp hx _ hm).and
    (ht.eventually_lt_const hm)).exists
  let k := l (s q).val
  have hk : v k ((s q).val - x) < v k x :=
    ((hd _ _).2 (Set.mem_range_self k)).trans_lt (hq.trans_le (hl _ k))
  have heq : m (s q).val = v k x := by
    simpa only [sub_add_cancel] using (hna k).add_eq_right_of_lt (map_neg_eq_map _) hk
  exact (hl x k).not_gt (heq ▸ (hgeom q).trans_lt hq')

end ScottishBookUniform
