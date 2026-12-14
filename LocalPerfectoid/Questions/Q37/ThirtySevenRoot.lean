module

public import LocalPerfectoid.Questions.Q37.ThirtySevenGraph

/-!
# A square root in the formal completion for Problem 37

We give a formal series whose square is restricted and which does not lie in
the fraction field of the restricted series ring.
-/

@[expose] public section

noncomputable section

namespace ScottishThirtySeven.Differential
open TauCeti.Huber Filter Topology PowerSeries

variable {K : Type} [NontriviallyNormedField K] (S : Differential K)

theorem v_mem (i : ℕ) : S.v i ∈ S.subfield := by
  change Tendsto (fun j => S.D j (S.v i)) atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with j hj
  exact (S.D_off _ _ hj.ne').symm

def element (i : ℕ) : S.A := (show ↥S.subfield from ⟨S.v i, S.v_mem i⟩)

def root : PowerSeries S.A := PowerSeries.mk S.element

theorem incl_root (i : ℕ) : S.incl (coeff i S.root) = S.v i := by
  rw [root, coeff_mk]
  rfl

variable [IsUltrametricDist K]

/-- The formal square is restricted. -/
theorem root_square [CharP K 2] :
    Tendsto (fun i => coeff i (S.root ^ 2)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun i : ℕ => i / 2) atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (j * 2)] with i hi
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hi
  have h := (S.v_lim.comp hdiv).norm.pow 2
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => norm_nonneg _) (fun i => ?_)
  change ‖coeff i (S.root ^ 2)‖ ≤ ‖S.v (i / 2)‖ ^ 2
  rw [← PowerSeries.map_frobenius_expand 2 (by decide), coeff_map, coeff_expand]
  split
  · rw [frobenius_def, ← S.square_incl, S.incl_root, S.norm_square]
  · rw [map_zero, norm_zero]
    exact sq_nonneg _

omit [IsUltrametricDist K] in
private theorem diff_product (q : PowerSeries S.A) (i j : ℕ) :
    S.D i (S.incl (coeff (j+i) (q*S.root))) =
      S.incl (coeff j q) * S.D i (S.v i) +
      ∑ p ∈ Finset.antidiagonal (j+i), S.v p.2 * S.D i (S.incl (coeff p.1 q)) := by
  rw [coeff_mul, map_sum, map_sum]
  simp only [map_mul, S.incl_root, S.D_mul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_eq_single_of_mem (j, i) (Finset.mem_antidiagonal.mpr rfl) ?_
  rintro ⟨a, b⟩ hab hne
  have hbi : i ≠ b := by
    intro h
    subst b
    exact hne (Prod.ext (add_right_cancel (Finset.mem_antidiagonal.mp hab)) rfl)
  simp only [S.D_off i b hbi, mul_zero]

private theorem restricted_bound (q : PowerSeries S.A)
    (hq : Tendsto (fun n => coeff n q) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, ‖S.D i (S.incl (coeff j q))‖ ≤ C := by
  obtain ⟨C, hC⟩ := hq.norm.bddAbove_range
  exact ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun i j =>
    (S.D_le _ i).trans (hC ⟨j, rfl⟩)⟩

/-- No nonzero restricted denominator clears this formal square root. -/
theorem no_denominator (q b : PowerSeries S.A) (hne : q ≠ 0)
    (hq : Tendsto (fun i => coeff i q) atTop (𝓝 0))
    (hb : Tendsto (fun i => coeff i b) atTop (𝓝 0)) :
    q * S.root ≠ b := by
  intro he
  obtain ⟨B, _, hB⟩ := S.restricted_bound b hb
  obtain ⟨C, hC0, hC⟩ := S.restricted_bound q hq
  apply hne
  apply PowerSeries.ext
  intro j
  rw [map_zero]
  by_contra hj
  have hj' : 0 < ‖S.incl (coeff j q)‖ :=
    norm_pos_iff.mpr (fun h => hj (S.incl_inj (h.trans (map_zero S.incl).symm)))
  obtain ⟨i, hi⟩ := S.D_unbounded ((B + C) / ‖S.incl (coeff j q)‖)
  have h := S.diff_product q i j
  rw [he] at h
  apply ((div_lt_iff₀ hj').mp hi).not_ge
  rw [mul_comm, ← norm_mul, eq_sub_of_add_eq h.symm]
  refine (norm_sub_le _ _).trans (add_le_add (hB _ _) ?_)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC0
  intro p _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (S.v_le p.2)).trans (hC i p.1)

end ScottishThirtySeven.Differential
