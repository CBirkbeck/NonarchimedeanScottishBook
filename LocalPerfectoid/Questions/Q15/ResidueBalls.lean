module
public import LocalPerfectoid.Questions.Q15.LimitProducts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Turning empty balls into incompatible divisibility conditions -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open TauCeti UniformSpace IsUltrametricDist Filter Topology

variable {K V : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CommRing V] (ι : V →+* K)

private theorem norm_centre (y : ℕ → K) {r : ℕ → ℝ} (hr : StrictAnti r)
    (hy : ∀ i, ‖y (i + 1) - y i‖ = r i) {i n : ℕ} (hi : i ≤ n) :
    ‖y n - y i‖ ≤ r i := by
  induction n, hi using Nat.le_induction with
  | base => rw [sub_self, norm_zero, ← hy]; exact norm_nonneg _
  | succ n h ih =>
    rw [← sub_add_sub_cancel (y (n + 1)) (y n) (y i)]
    exact (norm_add_le_max _ _).trans (max_le ((hy n).trans_le (hr.antitone h)) ih)

theorem no_common_residue (hd : ∀ x y, x ∣ y ↔ ‖ι y‖ ≤ ‖ι x‖)
    {r : ℕ → ℝ} {s : ℝ} (hr : StrictAnti r) (hl : Tendsto r atTop (𝓝 s))
    (y : ℕ → K) (hy : ∀ i, ‖y (i + 1) - y i‖ = r i)
    (he : ¬ ∃ x : K, ∀ i, ‖x - y i‖ ≤ r i)
    (u a : ℕ → V) (hu : ∀ i, ι (u i) = y (i + 1) - y i)
    (ht : Tendsto (fun n ↦ ‖ι (∏ i ∈ Finset.range n, a i)‖) atTop (𝓝 s)) :
    ¬∃ x : V, ∀ n : ℕ, (∏ i ∈ Finset.range n, a i) ∣ x + ∑ i ∈ Finset.range n, u i := by
  rintro ⟨x, hx⟩
  apply he
  refine ⟨y 0 - ι x, fun i ↦ ?_⟩
  obtain ⟨n, hi, hn⟩ := ((eventually_ge_atTop i).and
    (ht.eventually (gt_mem_nhds (hr.lt_of_tendsto hl i)))).exists
  have h := ((hd _ _).mp (hx n)).trans hn.le
  rw [map_add, map_sum] at h
  simp_rw [hu] at h
  rw [Finset.sum_range_sub, show ι x + (y n - y 0) = y n - (y 0 - ι x) by abel, norm_sub_rev] at h
  rw [← sub_add_sub_cancel (y 0 - ι x) (y n) (y i)]
  exact (norm_add_le_max _ _).trans (max_le h (norm_centre y hr hy hi))

theorem geometric_radii {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    let D := (1 - q)⁻¹
    let r := fun i : ℕ ↦ Real.exp (q ^ i - D)
    r 0 < 1 ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 (Real.exp (-D))) := by
  intro D r
  refine ⟨Real.exp_lt_one_iff.mpr ?_, strictAnti_nat_of_succ_lt ?_, ?_⟩
  · rw [pow_zero, sub_neg]
    exact (one_lt_inv₀ (sub_pos.mpr h1)).mpr (by linarith)
  · intro n
    apply Real.exp_strictMono
    rw [pow_succ]
    linarith [mul_lt_of_lt_one_right (pow_pos hq n) h1]
  · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).sub_const D
    rw [zero_sub] at ht
    exact (Real.continuous_exp.tendsto _).comp ht

end ScottishFifteen
end
