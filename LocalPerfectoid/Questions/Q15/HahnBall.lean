module

public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.Topology.MetricSpace.SphericallyComplete

/-! # Real Hahn fields are spherically complete -/

@[expose] public section
noncomputable section
namespace ScottishFifteen.Hahn

open HahnSeries Metric TauCeti

variable {k : Type} [Field k]

open Classical in
def size (x : HahnSeries ℝ k) : ℝ :=
  if x = 0 then 0 else Real.exp (-x.order)

@[simp] theorem size_zero : size (0 : HahnSeries ℝ k) = 0 := by simp [size]

theorem size_ne {x : HahnSeries ℝ k} (hx : x ≠ 0) :
    size x = Real.exp (-x.order) := by simp [size, hx]

theorem size_nonneg (x : HahnSeries ℝ k) : 0 ≤ size x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [size_ne hx]
  exact (Real.exp_pos _).le

theorem size_add (x y : HahnSeries ℝ k) : size (x + y) ≤ max (size x) (size y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hxy : x + y = 0
  · rw [hxy, size_zero]
    exact (size_nonneg x).trans (le_max_left _ _)
  rw [size_ne hx, size_ne hy, size_ne hxy, le_max_iff, Real.exp_le_exp, Real.exp_le_exp,
    neg_le_neg_iff, neg_le_neg_iff, ← min_le_iff]
  exact min_order_le_order_add hxy

def absv (k : Type) [Field k] : AbsoluteValue (HahnSeries ℝ k) ℝ where
  toFun := size
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [size_ne (mul_ne_zero hx hy), size_ne hx, size_ne hy, order_mul hx hy,
      neg_add, Real.exp_add]
  nonneg' := size_nonneg
  eq_zero' x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [size_ne hx]
    exact iff_of_false (Real.exp_pos _).ne' hx
  add_le' x y := (size_add x y).trans
    (max_le (le_add_of_nonneg_right (size_nonneg y)) (le_add_of_nonneg_left (size_nonneg x)))

theorem all_sizes (k : Type) [Field k] (r : ℝ) (hr : 0 < r) :
    ∃ x : HahnSeries ℝ k, size x = r :=
  ⟨single (-Real.log r) 1, by
    rw [size_ne (single_ne_zero one_ne_zero), order_single one_ne_zero, neg_neg, Real.exp_log hr]⟩

scoped instance hahnNorm (k : Type) [Field k] : NontriviallyNormedField (HahnSeries ℝ k) := by
  letI := (absv k).toNormedField
  apply NontriviallyNormedField.ofNormNeOne
  obtain ⟨x, hx⟩ := all_sizes k 2 (by norm_num)
  change ‖x‖ = 2 at hx
  exact ⟨x, norm_pos_iff.mp (by rw [hx]; norm_num), by rw [hx]; norm_num⟩

scoped instance hahnUltra (k : Type) [Field k] : IsUltrametricDist (HahnSeries ℝ k) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm size_add

theorem agree (x y : HahnSeries ℝ k) {r t : ℝ} (h : dist x y ≤ r)
    (ht : r < Real.exp (-t)) : x.coeff t = y.coeff t := by
  by_contra hne
  have he : (x - y).coeff t ≠ 0 := by rw [coeff_sub]; exact sub_ne_zero.mpr hne
  rw [dist_eq_norm] at h
  change size (x - y) ≤ r at h
  rw [size_ne (ne_zero_of_coeff_ne_zero he)] at h
  exact ht.not_ge ((Real.exp_le_exp.mpr (neg_le_neg (order_le_of_coeff_ne_zero he))).trans h)

theorem ball_of_agree (x y : HahnSeries ℝ k) {r : ℝ} (hr : 0 ≤ r)
    (he : ∀ t, r < Real.exp (-t) → x.coeff t = y.coeff t) : dist x y ≤ r := by
  rw [dist_eq_norm]
  change size (x - y) ≤ r
  by_cases hz : x - y = 0
  · rwa [hz, size_zero]
  rw [size_ne hz]
  by_contra! hlt
  exact hz (coeff_order_eq_zero.mp (by rw [coeff_sub, he _ hlt, sub_self]))

/-- The forced coefficients are consistent. The support below any one
forced exponent is contained in a single centre's well-ordered support. -/
scoped instance hahnComplete (k : Type) [Field k] :
    SphericallyCompleteSpace (HahnSeries ℝ k) := by
  classical
  refine ⟨fun {c r} hr hl ↦ ?_⟩
  let seen := fun t : ℝ ↦ ∃ i, r i < Real.exp (-t)
  let a := fun t : ℝ ↦ if h : seen t then (c h.choose).coeff t else 0
  have ha (t : ℝ) (i : ℕ) (hi : r i < Real.exp (-t)) : a t = (c i).coeff t := by
    have ht : seen t := ⟨i, hi⟩
    dsimp only [a]
    rw [dite_eq_left ht]
    rcases le_total i ht.choose with hij | hji
    · exact agree _ _ (hl hij (mem_closedBall_self (hr _))) hi
    exact (agree _ _ (hl hji (mem_closedBall_self (hr _))) ht.choose_spec).symm
  have hw : (Function.support a).IsPWO := by
    apply Set.IsWF.isPWO
    rw [Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    have ht : seen (f 0) := by
      by_contra hn
      apply hmem 0
      exact dite_eq_right hn
    obtain ⟨i, hi⟩ := ht
    apply Set.isWF_iff_no_descending_seq.mp (c i).isWF_support f hf
    intro n
    rw [mem_support, ← ha _ i (hi.trans_le (Real.exp_le_exp.mpr
      (neg_le_neg (hf.antitone (Nat.zero_le n)))))]
    exact hmem n
  exact ⟨⟨a, hw⟩, Set.mem_iInter.mpr fun i ↦
    ball_of_agree _ _ (hr i) (fun t ht ↦ ha t i ht)⟩

end ScottishFifteen.Hahn
end
