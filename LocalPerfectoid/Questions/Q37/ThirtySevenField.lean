module

public import LocalPerfectoid.Questions.Q37.ThirtySevenFieldCoeff

/-!
# Problem 37. A complete Laurent series field with coordinate derivations

Extend the coefficient derivations to Laurent series coefficientwise.
These maps satisfy the Leibniz rule by the finite convolution formula and
are contractions for the parameter valuation.
-/

@[expose] public section

noncomputable section

namespace ScottishThirtySeven

open HahnSeries MonoidWithZeroHom.ValueGroup₀
open scoped WithZero NNReal

abbrev SeriesField := LaurentSeries CoordField

def seriesDeriv (i : ℕ) : SeriesField →+ SeriesField where
  toFun x := x.map (coordDeriv i)
  map_zero' := HahnSeries.map_zero (coordDeriv i).toZeroHom
  map_add' _ _ := HahnSeries.map_add (coordDeriv i)

theorem seriesDeriv_mul (i : ℕ) (x y : SeriesField) :
    seriesDeriv i (x*y) = x * seriesDeriv i y + y * seriesDeriv i x := by
  rw [mul_comm y]
  change (x*y).map (coordDeriv i) = x * y.map (coordDeriv i) + x.map (coordDeriv i) * y
  ext n
  erw [map_coeff, coeff_mul, map_sum, coeff_add,
    coeff_mul_right' y.isPWO_support (support_map_subset y (coordDeriv i).toZeroHom),
    coeff_mul_left' x.isPWO_support (support_map_subset x (coordDeriv i).toZeroHom),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [coordDeriv_mul, mul_comm (y.coeff a.2)]
  rfl

theorem seriesDeriv_val_le (i : ℕ) (x : SeriesField) :
    Valued.v (seriesDeriv i x) ≤ Valued.v x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have hv : Valued.v x ≠ 0 := (map_ne_zero (Valued.v (R := SeriesField))).mpr hx
  apply (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero _ hv).mpr
  intro n hn
  change coordDeriv i (x.coeff n) = 0
  rw [(LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero _ hv).mp le_rfl n hn, map_zero]

private theorem constant_val_le (a : CoordField) :
    Valued.v (single (0 : ℤ) a : SeriesField) ≤ 1 := by
  rw [LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero _ one_ne_zero,
    WithZero.log_one, neg_zero]
  exact fun _ h ↦ coeff_single_of_ne h.ne

private theorem constant_val (a : CoordField) (ha : a ≠ 0) :
    Valued.v (single (0 : ℤ) a : SeriesField) = 1 := by
  refine le_antisymm (constant_val_le a) ?_
  have h := mul_le_of_le_one_right (show 0 ≤ Valued.v (single (0 : ℤ) a : SeriesField) from zero_le)
    (constant_val_le a⁻¹)
  rwa [← map_mul, single_mul_single, zero_add, mul_inv_cancel₀ ha,
    single_zero_one, map_one] at h

theorem seriesDeriv_one (i : ℕ) : coordDeriv i 1 = 0 := by
  have h := coordDeriv_mul i 1 1
  simp only [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- A complete nontrivially valued field of characteristic two with
an infinite family of independent coordinates and continuous derivations. -/
theorem differential_field :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (_ : CharP K 2) (π : K) (u : ℕ → K) (d : ℕ → K →+ K),
      (0 < ‖π‖ ∧ ‖π‖ < 1) ∧ (∀ i, d i π = 0) ∧ (∀ i, ‖u i‖ = 1) ∧
      (∀ i x y, d i (x*y) = x*d i y + y*d i x) ∧ (∀ i, Continuous (d i)) ∧
      (∀ i j, d i (u j) = if i=j then 1 else 0) := by
  let t : SeriesField := single (1 : ℤ) 1
  have ht : Valued.v t = WithZero.exp (-1 : ℤ) :=
    LaurentSeries.valuation_single_zpow CoordField 1
  have htn : Valued.v t ≠ 0 := by rw [ht]; exact WithZero.exp_ne_zero
  have ht1 : Valued.v t < 1 := by
    rw [ht, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
  let : Valuation.RankOne (Valued.v (R := SeriesField)) :=
    { hom' := (WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num)).comp embedding
      strictMono' := (WithZeroMulInt.toNNReal_strictMono
        (show (1 : ℝ≥0) < 2 by norm_num)).comp embedding_strictMono
      exists_val_nontrivial := ⟨t,htn,ht1.ne⟩ }
  let : NontriviallyNormedField SeriesField := Valued.toNontriviallyNormedField _ ℤᵐ⁰
  have : IsUltrametricDist SeriesField :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (Valued.isNonarchimedean_norm _ ℤᵐ⁰)
  have : CharP SeriesField 2 :=
    charP_of_injective_ringHom
      ((HahnSeries.ofPowerSeries ℤ CoordField).comp PowerSeries.C).injective 2
  refine ⟨SeriesField,inferInstance,inferInstance,inferInstance,inferInstance,
    t,fun j ↦ single 0 (coord j),seriesDeriv,⟨?_,?_⟩,?_,?_,seriesDeriv_mul,?_,?_⟩
  · exact norm_pos_iff.mpr (fun h ↦ htn (by rw [h,map_zero]))
  · exact Valued.toNormedField.norm_lt_one_iff.mpr ht1
  · intro i
    change (single (1 : ℤ) (1 : CoordField)).map (coordDeriv i) = 0
    erw [HahnSeries.map_single (coordDeriv i).toZeroHom]
    change single (1 : ℤ) (coordDeriv i 1) = 0
    simp [seriesDeriv_one]
  · exact fun j ↦ Valued.toNormedField.norm_eq_one_iff.mpr (constant_val _ (coord_ne_zero j))
  · intro i
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact Valued.toNormedField.norm_le_iff.mpr (seriesDeriv_val_le i _)
  · intro i j
    change (single (0 : ℤ) (coord j)).map (coordDeriv i) = _
    erw [HahnSeries.map_single (coordDeriv i).toZeroHom]
    change single (0 : ℤ) (coordDeriv i (coord j)) = _
    rw [coordDeriv_coord]
    split <;> simp

end ScottishThirtySeven
