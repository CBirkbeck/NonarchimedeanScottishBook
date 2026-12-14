module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.SpectralFormula
public import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# A common normalization for Berkovich spectrum points

On an ultrametric normed ring that is a field, each bounded multiplicative
seminorm is nonarchimedean because the natural numbers are bounded. If a
parameter is larger than one everywhere, continuously varying the exponent
gives each point the same value on that parameter.
-/

public section

namespace ScottishBookUniform

open TauCeti

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A]

/-- On an ultrametric normed ring that is a field, each point of the spectrum
is nonarchimedean, including when the given norm of one exceeds one. -/
theorem spectrum_nonarchimedean (hA : IsField A) (α : Spectrum A) :
    IsNonarchimedean α := by
  let _ : Field A := hA.toField
  let v : AbsoluteValue A ℝ :=
    { toFun := α
      map_mul' := map_mul α
      nonneg' := apply_nonneg α
      eq_zero' := fun _ ↦ map_eq_zero α
      add_le' := map_add_le_add α }
  change IsNonarchimedean v
  apply AbsoluteValue.isNonarchimedean_iff_bddAbove_range_natCast.mpr
  refine ⟨‖(1 : A)‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine (α.apply_le_norm n).trans ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih le_rfl)

omit [IsUltrametricDist A] in
private theorem rpow_nonarchimedean (α : Spectrum A) (hα : IsNonarchimedean α)
    {c : ℝ} (hc : 0 < c) : IsNonarchimedean (fun a ↦ (α a) ^ c) := by
  intro a b
  apply le_max_iff.mpr
  rcases le_max_iff.mp (hα a b) with h | h
  · exact Or.inl (Real.rpow_le_rpow (apply_nonneg α _) h hc.le)
  · exact Or.inr (Real.rpow_le_rpow (apply_nonneg α _) h hc.le)

private noncomputable def point_rpow (α : Spectrum A) (hα : IsNonarchimedean α)
    (c : ℝ) (hc : 0 < c) : MulRingSeminorm A where
  toFun a := α a ^ c
  map_zero' := by rw [map_zero, Real.zero_rpow hc.ne']
  map_one' := by rw [map_one, Real.one_rpow]
  map_mul' a b := by
    rw [map_mul, Real.mul_rpow (apply_nonneg α _) (apply_nonneg α _)]
  add_le' a b :=
    (rpow_nonarchimedean α hα hc a b).trans
      (max_le_add_of_nonneg (Real.rpow_nonneg (apply_nonneg α _) _)
        (Real.rpow_nonneg (apply_nonneg α _) _))
  neg' a := by rw [map_neg_eq_map]

/-- Each point is rescaled to take the value 2 on π, continuously in the point
and without changing the strict unit ball or the support. -/
theorem exists_normalization (hA : IsField A) (π : A)
    (hπ : ∀ α : Spectrum A, 1 < α π) :
    ∃ v : Spectrum A → MulRingSeminorm A,
      (∀ α, IsNonarchimedean (v α)) ∧
      (∀ α, v α π = 2) ∧
      (∀ a : A, Continuous (fun α ↦ v α a)) ∧
      (∀ α a, v α a < 1 ↔ α a < 1) ∧
      (∀ α a, 0 < α a → 0 < v α a) := by
  let c := fun α : Spectrum A ↦ Real.log 2 / Real.log (α π)
  have hc (α : Spectrum A) : 0 < c α :=
    div_pos (Real.log_pos one_lt_two) (Real.log_pos (hπ α))
  have hc' : Continuous c :=
    continuous_const.div ((Spectrum.continuous_eval π).log
      (fun α ↦ (zero_lt_one.trans (hπ α)).ne')) (fun α ↦ (Real.log_pos (hπ α)).ne')
  refine ⟨fun α ↦ point_rpow α (spectrum_nonarchimedean hA α) (c α) (hc α),
    fun α ↦ rpow_nonarchimedean α (spectrum_nonarchimedean hA α) (hc α), ?_, ?_, ?_, ?_⟩
  · intro α
    change α π ^ (Real.log 2 / Real.log (α π)) = (2 : ℝ)
    rw [Real.rpow_def_of_pos (zero_lt_one.trans (hπ α)),
      mul_div_cancel₀ _ (Real.log_pos (hπ α)).ne', Real.exp_log zero_lt_two]
  · exact fun a ↦ (Spectrum.continuous_eval a).rpow hc' (fun α ↦ Or.inr (hc α))
  · exact fun α a ↦ Real.rpow_lt_one_iff' (apply_nonneg α a) (hc α)
  · exact fun α _ ha ↦ Real.rpow_pos_of_pos ha (c α)

end ScottishBookUniform
