module
public import LocalPerfectoid.Questions.Q39.Interpolation

/-! # Interpolation at powers of one Tate variable -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic
open Polynomial TauCeti
open scoped Classical

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ}

local notation "T" => Affinoid.Tate K d

def coord (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (s : Fin d) :
    Affinoid.Tate K d := ⟨MvPowerSeries.X s, MvPowerSeries.isRestricted_X _ _⟩

omit [CompleteSpace K] in
theorem coord_norm (s : Fin d) (n : ℕ) : ‖coord K s ^ n‖ = 1 := by
  have h : ‖coord K s‖ = 1 := MvPowerSeries.norm_X (c := fun _ ↦ 1) s
  rw [norm_pow, h, one_pow]

omit [CompleteSpace K] in
theorem coord_sep (s : Fin d) (i j : ℕ) (hij : i < j) :
    ‖coord K s ^ j - coord K s ^ i‖ = 1 := by
  apply le_antisymm
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (by simp only [norm_neg, coord_norm, max_self, le_refl])
  refine le_trans ?_ (MvPowerSeries.norm_coeff_le_norm _ (Finsupp.single s j))
  have hn : (Finsupp.single s j : Fin d →₀ ℕ) ≠ Finsupp.single s i := by
    intro h
    have h' := DFunLike.congr_fun h s
    simp at h'
    omega
  change 1 ≤ ‖MvPowerSeries.coeff (Finsupp.single s j)
    ((MvPowerSeries.X s : MvPowerSeries (Fin d) K) ^ j - MvPowerSeries.X s ^ i)‖
  simp [MvPowerSeries.coeff_X_pow, hn]

omit [CompleteSpace K] in
theorem norm_unit (a : T) (hu : IsUnit a)
    (ha : MvPowerSeries.constantCoeff a.val = 1) : ‖a‖ ≤ 1 := by
  obtain ⟨t, ht⟩ := MvPowerSeries.exists_norm_coeff_eq_norm a
  rw [← ht]
  by_cases h : t = 0
  · rw [h, MvPowerSeries.coeff_zero_eq_constantCoeff, ha, norm_one]
  have e := MvPowerSeries.norm_coeff_mul_prod_lt_of_isUnit hu h
  simpa [ha, Finsupp.prod] using e.le

omit [CompleteSpace K] in
theorem coeff_bound (s : Fin d) (p : T[X]) (hp : p.Monic) (n : ℕ)
    (hn : p.natDegree ≤ n)
    (h : ∀ i, i ≤ n → IsUnit (p.reverse.eval (coord K s ^ (i + 1)))) :
    ∀ i, i < p.natDegree → ‖p.coeff i‖ ≤ 1 := by
  have he (i : ℕ) (hi : i ≤ n) : ‖p.reverse.eval (coord K s ^ (i + 1))‖ ≤ 1 := by
    refine norm_unit _ (h i hi) ?_
    let ρ : T →+* K := MvPowerSeries.constantCoeff.comp (T).subtype
    change ρ _ = 1
    have hr : ρ (coord K s) = 0 := MvPowerSeries.constantCoeff_X _
    rw [← eval₂_at_apply, map_pow, hr, zero_pow (Nat.succ_ne_zero _), eval₂_at_zero,
      coeff_zero_reverse, hp.leadingCoeff, map_one]
  have hb := interpolate n (fun i ↦ coord K s ^ (i + 1)) (fun i ↦ (coord_norm _ _).le)
    (fun i j h ↦ coord_sep _ _ _ (Nat.succ_lt_succ h)) p.reverse
    (by rw [reverse_natDegree]; omega) he
  intro i hi
  have ht := hb (p.natDegree - i)
  rw [coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hi.le] at ht
  exact ht

omit [CompleteSpace K] in
theorem field_empty [IsEmpty (Fin d)] : IsField T := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ ?_⟩
  have h0 (t : Fin d →₀ ℕ) : t = 0 := by ext s; exact isEmptyElim s
  have h : IsUnit x := by
    apply (MvPowerSeries.isUnit_iff_constantCoeff_ne_zero_and_norm_coeff_mul_prod_lt x).mpr
    refine ⟨fun he ↦ hx ?_, fun t ht ↦ (ht (h0 t)).elim⟩
    apply Subtype.ext
    apply MvPowerSeries.ext
    intro t
    rw [h0 t, MvPowerSeries.coeff_zero_eq_constantCoeff, he]
    exact (map_zero _).symm
  exact h.exists_right_inv

end ScottishThirtyNine.Charts.Intrinsic
end
