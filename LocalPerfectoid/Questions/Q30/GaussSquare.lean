module

public import LocalPerfectoid.Questions.Q30.ScalarSquare

/-!
# Squares for the multivariate Gauss norm

Squaring doubles all the exponents and squares the corresponding
coefficients. In particular, a coefficient attaining the Gauss norm
still gives equality at its doubled exponent.
-/

@[expose] public section
namespace ScottishThirty.Patching.Restricted

theorem gauss_char (n : ℕ) (R : Type) [NormedCommRing R] [IsUltrametricDist R]
    [CharP R 2] : CharP (Gauss n R) 2 := by
  let : CharP (MvPowerSeries (Fin n) R) 2 :=
    charP_of_injective_ringHom (f := MvPowerSeries.C) MvPowerSeries.C_injective 2
  exact (MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1)).subtype.charP
    Subtype.val_injective 2

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] [CharP R 2] {n : ℕ}

theorem coeff_gauss_square (f : Gauss n R) (i : Fin n →₀ ℕ) :
    ∃ y : R, MvPowerSeries.coeff i (f ^ 2).val = y ^ 2 := by
  rw [Subring.coe_pow,← MvPowerSeries.map_frobenius_expand 2 (by decide),
    MvPowerSeries.coeff_map]
  exact ⟨_,rfl⟩

theorem coeff_double (f : Gauss n R) (i : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (2 • i) (f ^ 2).val = (MvPowerSeries.coeff i f.val) ^ 2 := by
  rw [Subring.coe_pow,← MvPowerSeries.map_frobenius_expand 2 (by decide),
    MvPowerSeries.coeff_map,MvPowerSeries.coeff_expand_smul,frobenius_def]

theorem norm_gauss_square (h : ∀ x : R, ‖x ^ 2‖ = ‖x‖ ^ 2) (f : Gauss n R) :
    ‖f ^ 2‖ = ‖f‖ ^ 2 := by
  refine (norm_pow_le' f (by decide : 0 < 2)).antisymm ?_
  obtain ⟨i,hi⟩ := MvPowerSeries.exists_norm_coeff_eq_norm f
  have he := MvPowerSeries.norm_coeff_le_norm (f ^ 2) (2 • i)
  rwa [coeff_double,h,hi] at he

end ScottishThirty.Patching.Restricted
