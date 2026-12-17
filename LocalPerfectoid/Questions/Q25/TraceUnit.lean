module

public import LocalPerfectoid.Questions.Q25.UnitBasis
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KummerPolynomial

/-! # Trace and scalar values in finite extensions of ultrametric fields -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function Module Finset IsUltrametricDist Polynomial IntermediateField
open scoped IntermediateField

variable {F L : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NontriviallyNormedField L] [NormedAlgebra F L]

theorem ultra_extension (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [NontriviallyNormedField L] [NormedAlgebra F L] : IsUltrametricDist L := by
  apply isUltrametricDist_of_forall_norm_natCast_le_one
  intro n
  rw [← map_natCast (algebraMap F L), norm_algebraMap']
  exact norm_natCast_le_one F n

theorem norm_trace_le (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [NormedAlgebra F L] [FiniteDimensional F L] (x : L) :
    ‖Algebra.trace F L x‖ ≤ ‖x‖ := by
  have h := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := F) x)
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, norm_mul, norm_neg]
  apply (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one _ _)).trans
  rw [nextCoeff_of_natDegree_pos h, NormedAlgebra.norm_eq_spectralNorm F x,
    spectralNorm, spectralValue]
  have hd : (↑(minpoly F x).natDegree : ℝ) - ↑((minpoly F x).natDegree - 1) = 1 := by
    rw [Nat.cast_sub h, Nat.cast_one, sub_sub_cancel]
  simpa only [spectralValueTerms_of_lt_natDegree _ (Nat.sub_lt h Nat.one_pos),
    hd, div_one, Real.rpow_one] using le_ciSup (spectralValueTerms_bddAbove (minpoly F x))
      ((minpoly F x).natDegree - 1)

variable {C : Type} [NontriviallyNormedField C] [IsAlgClosed C]

/-- Every norm of an algebraic extension already occurs in the scalar field. -/
theorem scalar_norm [Algebra.IsAlgebraic F L] (h : ∀ x : F, ∃ c : C, ‖c‖ = ‖x‖)
    (x : L) : ∃ c : C, ‖c‖ = ‖x‖ := by
  have hx := Algebra.IsIntegral.isIntegral (R := F) x
  let n := (minpoly F x).natDegree
  have hn : 0 < n := minpoly.natDegree_pos hx
  obtain ⟨c, hc⟩ := h ((minpoly F x).coeff 0)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  refine ⟨d, ?_⟩
  rw [NormedAlgebra.norm_eq_spectralNorm F x,
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
    Real.eq_rpow_inv (norm_nonneg d) (norm_nonneg _) (Nat.cast_ne_zero.mpr hn.ne'),
    Real.rpow_natCast, ← norm_pow, hd, hc]

end ScottishTwentyFive.Eventual.Stable
end
