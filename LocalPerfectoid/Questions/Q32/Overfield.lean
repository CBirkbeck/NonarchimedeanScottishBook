module
public import LocalPerfectoid.Questions.Q32.Radii
public import LocalPerfectoid.Questions.Q32.Series
/-! # A field with all positive reals in the divisible hull of its value group -/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Laurent
open UniformSpace IsUltrametricDist Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {I : Submodule ℚ ℝ}

instance series_one {A : Type} [NormedCommRing A] [IsUltrametricDist A] [NormOneClass A] :
    NormOneClass (Series A I) where
  norm_one := by rw [← map_one (c (A := A) I), norm_c, norm_one]

theorem leading (h : Disjoint (valueSpace K) I) {x : Series K I} (hx : x ≠ 0) :
    ∃ (i : I) (a : K), a ≠ 0 ∧ ‖x‖ = ‖a‖ * Real.exp i.val ∧ ‖x - term i a‖ < ‖x‖ := by
  have hp := norm_pos_iff.mpr hx
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x ‖x‖ hp
  change dist x (↑y : Series K I) < ‖x‖ at hy
  rw [dist_eq_norm] at hy
  have hn : ‖x‖ = ‖(↑y : Series K I)‖ := by
    simpa only [norm_neg] using norm_eq_of_add_norm_lt_max
      (x := x) (y := -(↑y : Series K I)) (by
        rw [norm_neg, ← sub_eq_add_neg]; exact hy.trans_le (le_max_left ..))
  rw [Completion.norm_coe] at hn
  obtain ⟨i, hi⟩ := attains y
  have he := hn.trans hi
  have ha : cf y i ≠ 0 := fun hh ↦ hp.ne' (by rw [he, hh, norm_zero, zero_mul])
  refine ⟨i, cf y i, ha, he, ?_⟩
  have hb : ‖(↑y : Series K I) - term i (cf y i)‖ < ‖x‖ := by
    rw [term, ← Completion.coe_sub, Completion.norm_coe]
    obtain ⟨j, hj⟩ := attains (y - mono i (cf y i))
    change size _ < _
    rw [hj, sub_eq_add_neg, cf_add, cf_neg, cf_mono]
    split
    next e => subst j; simpa using hp
    next e =>
      rw [neg_zero, add_zero]
      exact lt_of_le_of_ne ((term_le y j).trans_eq hn.symm)
        (fun hh ↦ e (independent h i j ha (he.symm.trans hh.symm)))
  have hs := (norm_add_le_max _ _).trans_lt (max_lt hy hb)
  rwa [sub_add_sub_cancel] at hs

/-- The inverse of the leading term controls both the norm and the units. -/
theorem approximate_inverse (h : Disjoint (valueSpace K) I) {x : Series K I} (hx : x ≠ 0) :
    ∃ u : Series K I, ‖u‖ * ‖x‖ = 1 ∧ ‖1 - u * x‖ < 1 := by
  obtain ⟨i, a, ha, he, hl⟩ := leading h hx
  let u := term (-i) a⁻¹
  have hu : u * term i a = 1 := by
    unfold u
    rw [term_mul, neg_add_cancel, inv_mul_cancel₀ ha]
    exact Completion.coe_one (Poly K I)
  have hv : ‖u‖ * ‖x‖ = 1 := by
    unfold u
    rw [he, norm_term, Submodule.coe_neg, Real.exp_neg, norm_inv, mul_mul_mul_comm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  refine ⟨u, hv, ?_⟩
  let : Nontrivial (Series K I) := NormOneClass.nontrivial
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr (left_ne_zero_of_mul (hu.trans_ne one_ne_zero))
  have hh := (norm_mul_le u _).trans_lt (mul_lt_mul_of_pos_left hl hpos)
  rwa [mul_sub, hu, hv, norm_sub_rev] at hh

theorem norm_product (h : Disjoint (valueSpace K) I) (x y : Series K I) :
    ‖x * y‖ = ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨u, hu, hb⟩ := approximate_inverse h hx
  have hd := (norm_mul_le _ y).trans_lt (mul_lt_mul_of_pos_right hb (norm_pos_iff.mpr hy))
  rw [sub_mul, one_mul, one_mul, mul_assoc] at hd
  have he : ‖y‖ = ‖u * (x * y)‖ := by
    simpa only [norm_neg] using norm_eq_of_add_norm_lt_max (x := y) (y := -(u * (x * y)))
      (by rw [norm_neg, ← sub_eq_add_neg]; exact hd.trans_le (le_max_left ..))
  refine (norm_mul_le _ _).antisymm ?_
  have hh := mul_le_mul_of_nonneg_left (he.trans_le (norm_mul_le _ _)) (norm_nonneg x)
  rwa [← mul_assoc, mul_comm ‖x‖ ‖u‖, hu, one_mul] at hh

abbrev field (h : Disjoint (valueSpace K) I) : NontriviallyNormedField (Series K I) :=
  letI : Nontrivial (Series K I) := NormOneClass.nontrivial
  letI := Field.ofIsUnitOrEqZero (R := Series K I) (by
    intro x
    by_cases hx : x = 0
    · exact Or.inr hx
    obtain ⟨u, _, hb⟩ := approximate_inverse h hx
    have hu := isUnit_one_sub_of_norm_lt_one hb
    rw [sub_sub_cancel] at hu
    exact Or.inl (isUnit_of_mul_isUnit_right hu))
  { (inferInstance : NormedCommRing (Series K I)), (inferInstance : Field (Series K I)) with
    norm_mul := norm_product h
    non_trivial := by
      obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
      exact ⟨c I a, by rwa [norm_c]⟩ }

end ScottishThirtyTwo.Laurent
end
