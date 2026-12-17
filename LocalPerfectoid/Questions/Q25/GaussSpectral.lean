module

public import LocalPerfectoid.Questions.Q25.RankDomain
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import TauCeti.RingTheory.Affinoid.MinimalPolynomial
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.FractionField

/-! # Identifying the generic spectral norm with the affinoid spectral norm -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries Polynomial
open _root_.MvPowerSeries

local notation "𝕋" n : max K : max => IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)
local notation "𝔽" n : max K : max => GaussFractionField (Fin n) K (fun _ ↦ 1)

variable {K A L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [Algebra K A] [IsDomain A] (hA : IsAffinoidAlgebra K A)
    {n : ℕ} [Algebra (𝕋 n K) A] [IsScalarTower K (𝕋 n K) A]
    [Module.Finite (𝕋 n K) A] [FaithfulSMul (𝕋 n K) A]
    [Field L] [Algebra A L] [Algebra (𝕋 n K) L] [IsScalarTower (𝕋 n K) A L]
    [Algebra (𝔽 n K) L] [IsScalarTower (𝕋 n K) (𝔽 n K) L]

include hA in
/-- Express both sides using the same coefficients of the minimal polynomial. -/
theorem spectral_eq (f : A) :
    spectralNorm (𝔽 n K) L (algebraMap A L f) = supSeminorm K f := by
  have : Algebra.IsIntegral (𝕋 n K) A := Algebra.IsIntegral.of_finite _ _
  have hf := Algebra.IsIntegral.isIntegral (R := 𝕋 n K) f
  rw [spectralNorm, minpoly.isIntegrallyClosed_eq_field_fractions _ L hf,
    hA.supSeminorm_eq_iSup_minpoly_coeff_rpow (A := 𝕋 n K) f]
  let P := minpoly (𝕋 n K) f
  let Q := P.map (algebraMap (𝕋 n K) (𝔽 n K))
  have hdeg : Q.natDegree = P.natDegree := (minpoly.monic hf).natDegree_map _
  let w (i : Fin P.natDegree) :=
    supSeminorm K (P.coeff i) ^ (1 / (P.natDegree - i : ℝ))
  have hw (i : Fin P.natDegree) : spectralValueTerms Q i = w i := by
    rw [spectralValueTerms, hdeg, ite_eq_left i.isLt]
    simp only [Q, w, Polynomial.coeff_map, norm_algebraMap_gaussFractionField,
      supSeminorm_eq_norm]
  change spectralValue Q = ⨆ i, w i
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Real.iSup_le (fun i ↦ ?_) (spectralValue_nonneg _))
  · by_cases hi : i < P.natDegree
    · exact (hw ⟨i, hi⟩).trans_le (le_ciSup (Set.finite_range w).bddAbove _)
    · rw [spectralValueTerms_of_natDegree_le _ (by omega)]
      exact Real.iSup_nonneg (fun i ↦ Real.rpow_nonneg (supSeminorm_nonneg _) _)
  · exact (hw i).symm.trans_le (le_ciSup (spectralValueTerms_bddAbove Q) i.val)

end ScottishTwentyFive.Eventual.Stable
end
