module

public import LocalPerfectoid.Questions.Q20.SlopeIndex
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Two sums controlling all continuous multiplicative seminorms -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology

variable {A : Type*} [CommRing A] [TopologicalSpace A] (v : MulRingSeminorm A)
  (h : IsNonarchimedean v) (hc : Continuous v)
include h hc

private theorem series_upper {f : ℕ → A} (hs : Summable f) {c : ℝ} (hc₀ : 0 ≤ c)
    (hb : ∀ i, v (f i) ≤ c) : v (∑' i, f i) ≤ c := by
  apply le_of_tendsto ((hc.tendsto _).comp hs.tendsto_sum_tsum_nat)
  filter_upwards with n
  change v (∑ i ∈ Finset.range n, f i) ≤ c
  induction n with
  | zero => simpa using hc₀
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (h _ _).trans (max_le ih (hb n))

private theorem series_lower {f : ℕ → A} (hs : Summable f) {m : ℕ} (hp : 0 < v (f m))
    (hb : ∀ i, i ≠ m → v (f i) < v (f m)) : v (f m) ≤ v (∑' i, f i) := by
  apply ge_of_tendsto ((hc.tendsto _).comp hs.tendsto_sum_tsum_nat)
  filter_upwards [eventually_gt_atTop m] with n hn
  change v (f m) ≤ v (∑ i ∈ Finset.range n, f i)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hn)]
  apply le_of_eq
  symm
  apply h.add_eq_right_of_lt (map_neg_eq_map v)
  rcases (Finset.range n |>.erase m).eq_empty_or_nonempty with hem | hne
  · rw [hem, Finset.sum_empty, map_zero]
    exact hp
  refine (h.apply_sum_le_sup hne).trans_lt ((Finset.sup'_lt_iff _).mpr ?_)
  exact fun i hi ↦ hb i (Finset.mem_erase.mp hi).1

/-- A common slope controls both sums above, and one term of one sum
dominates at each normalized point, giving the lower bound. -/
theorem two_series {C D : ℝ} (hC : 0 < C) (hD : 8 ≤ D)
    {r X : ℝ} (hr : 0 < r) (hr' : r < 1) (hX : 0 ≤ X) (hX' : X ≤ 1)
    (f : ℕ → A) (s : ℕ → ℕ → A) (hs : ∀ j, Summable (s j))
    (hs' : ∀ j i, s j i = if i%2 = j then f i else 0)
    (hu : ∀ i : ℕ, v (f i) ≤ r ^ i * X ^ (C⁻¹ + (2 * (C * D ^ i))⁻¹))
    (he : ∀ i : ℕ, r ^ (C * D ^ i) ≤ X → v (f i) = r ^ i * X ^ (C⁻¹ + (C * D ^ i)⁻¹)) :
    r * X ^ (2 / C) ≤ max (v (∑' i, s 0 i)) (v (∑' i, s 1 i)) ∧
    max (v (∑' i, s 0 i)) (v (∑' i, s 1 i)) ≤ X ^ C⁻¹ := by
  have hd : 0 < D := by linarith
  constructor
  · rcases hX.eq_or_lt with h0 | hx
    · rw [← h0, Real.zero_rpow (by positivity : (2 : ℝ) / C ≠ 0), mul_zero]
      exact (apply_nonneg v _).trans (le_max_left _ _)
    obtain ⟨m, hm, hlt⟩ := slope_dominant hC hD hr hr' hx hX' (fun i ↦ v (f i)) hu he
    have heq : s (m%2) m = f m := by rw [hs', ite_eq_left rfl]
    have hp : 0 < v (s (m%2) m) := by
      rw [heq]
      exact lt_of_lt_of_le (by positivity) hm
    have hlt' (i : ℕ) (hi : i ≠ m) : v (s (m%2) i) < v (s (m%2) m) := by
      rw [hs' _ i]
      split
      · rename_i hh
        rw [heq]
        exact hlt i hi hh
      · rw [map_zero]
        exact hp
    rw [← heq] at hm
    apply (hm.trans (series_lower v h hc (hs _) hp hlt')).trans
    rcases show m%2 = 0 ∨ m%2 = 1 by omega with a | a
    · rw [a]; exact le_max_left _ _
    · rw [a]; exact le_max_right _ _
  · have hb (j i : ℕ) : v (s j i) ≤ X ^ C⁻¹ := by
      rw [hs']
      split
      · apply (hu i).trans
        apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr.le hr'.le)).trans
        exact Real.rpow_le_rpow_of_exponent_ge' hX hX' (by positivity)
          (le_add_of_nonneg_right (by positivity))
      · rw [map_zero]; positivity
    exact max_le (series_upper v h hc (hs 0) (by positivity) (hb 0))
      (series_upper v h hc (hs 1) (by positivity) (hb 1))

end ScottishTwenty.Shell
end
