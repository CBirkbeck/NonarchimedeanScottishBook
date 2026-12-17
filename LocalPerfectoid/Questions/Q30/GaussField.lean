module

public import LocalPerfectoid.Questions.Q30.Restriction
public import LocalPerfectoid.Questions.Q30.Radii

/-! # Irrational Gauss points
Adapt the leading-term argument of Q32/Overfield to the two integral
exponents and a trivially valued residue field. -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open UniformSpace IsUltrametricDist
variable {k : Type} [Field k] {s : ℝ}

theorem unique (hs : Irrational s) : Function.Injective (W s s) := by
  intro i j h
  simp only [W, max_self, wt, Real.exp_eq_exp] at h
  exact Radii.weight_injective hs h

theorem leading (hs : Irrational s) {x : R k s s} (hx : x ≠ 0) :
    ∃ (i : Exp) (a : k), a ≠ 0 ∧ ‖x‖ = W s s i ∧ ‖x - term i a‖ < ‖x‖ := by
  obtain ⟨y, i, hi, e, hy⟩ := detecting hx
  refine ⟨i, cf y i, hi, e, ?_⟩
  have hb : ‖(↑y : R k s s) - term i (cf y i)‖ < ‖x‖ := by
    rw [term, ← Completion.coe_sub, Completion.norm_coe]
    change size _ < _
    rcases attains (y - mono i (cf y i)) with h | ⟨j, hj, h⟩
    · exact h.trans_lt (norm_pos_iff.mpr hx)
    change cf y j - cf (mono i (cf y i) : Poly k s s) j ≠ 0 at hj
    rw [cf_mono] at hj
    split at hj
    next he => subst j; simp at hj
    next he =>
      rw [sub_zero] at hj
      have hn : ‖x‖ = ‖(↑y : R k s s)‖ := by
        simpa only [norm_neg] using norm_eq_of_add_norm_lt_max
          (x := x) (y := -(↑y : R k s s)) (by
            rw [norm_neg, ← sub_eq_add_neg]; exact hy.trans_le (le_max_left ..))
      rw [Completion.norm_coe] at hn
      rw [h]
      exact lt_of_le_of_ne ((term_le y j hj).trans_eq hn.symm)
        (fun ht ↦ he (unique hs (e.symm.trans ht.symm)))
  have hh := (norm_add_le_max _ _).trans_lt (max_lt hy hb)
  rwa [sub_add_sub_cancel] at hh

theorem approximate_inverse (h : Irrational s) {x : R k s s} (hx : x ≠ 0) :
    ∃ u : R k s s, ‖u‖ * ‖x‖ = 1 ∧ ‖1 - u * x‖ < 1 := by
  obtain ⟨i, a, ha, he, hl⟩ := leading h hx
  let u : R k s s := term (-i) a⁻¹
  have hu : u * term i a = 1 := by
    unfold u
    rw [term_mul, neg_add_cancel, inv_mul_cancel₀ ha]
    exact Completion.coe_one (Poly k s s)
  have hv : ‖u‖ * ‖x‖ = 1 := by
    unfold u
    rw [he, norm_term _ (inv_ne_zero ha), W, W, max_self, max_self, ← wt_add, neg_add_cancel]
    simp [wt]
  refine ⟨u, hv, ?_⟩
  let : Nontrivial (R k s s) := NormOneClass.nontrivial
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr (left_ne_zero_of_mul (hu.trans_ne one_ne_zero))
  have hh := (norm_mul_le u _).trans_lt (mul_lt_mul_of_pos_left hl hpos)
  rwa [mul_sub, hu, hv, norm_sub_rev] at hh

theorem norm_product (h : Irrational s) (x y : R k s s) :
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

abbrev field (h : Irrational s) : NontriviallyNormedField (R k s s) :=
  letI : Nontrivial (R k s s) := NormOneClass.nontrivial
  letI := Field.ofIsUnitOrEqZero (R := R k s s) (by
    intro x
    by_cases hx : x = 0
    · exact Or.inr hx
    obtain ⟨u, _, hb⟩ := approximate_inverse h hx
    have hu := isUnit_one_sub_of_norm_lt_one hb
    rw [sub_sub_cancel] at hu
    exact Or.inl (isUnit_of_mul_isUnit_right hu))
  { (inferInstance : NormedCommRing (R k s s)), (inferInstance : Field (R k s s)) with
    norm_mul := norm_product h
    non_trivial := by
      refine ⟨term (-1, 0) (1 : k), ?_⟩
      rw [norm_term _ one_ne_zero]
      simp [W, wt, Real.one_lt_exp_iff] }

end ScottishThirty.Annulus
end
