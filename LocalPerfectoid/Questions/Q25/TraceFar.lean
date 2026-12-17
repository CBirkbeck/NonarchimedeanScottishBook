module

public import LocalPerfectoid.Questions.Q25.TraceUnit

/-! # Separation from algebraic elements of small degree -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function Module Finset IsUltrametricDist Polynomial IntermediateField
open scoped IntermediateField

variable {E L M : Type} [NontriviallyNormedField E] [IsUltrametricDist E]
    [NontriviallyNormedField L] [NormedAlgebra E L] [FiniteDimensional E L]
    [IsUltrametricDist L] [CompleteSpace L] [NontriviallyNormedField M]
    [NormedAlgebra L M] [Algebra E M] [IsScalarTower E L M]
    [Algebra.IsAlgebraic L M] [Algebra.IsAlgebraic E M]
    {p : ℕ} [Fact p.Prime]

omit [IsUltrametricDist E] [IsUltrametricDist L] [CompleteSpace L] in
private theorem small_minpoly (hr : finrank E L = p)
    (α : M) (hd : (minpoly E α).natDegree < p) :
    minpoly L α = (minpoly E α).map (algebraMap E L) := by
  have hα := Algebra.IsIntegral.isIntegral (R := E) α
  have hα' := Algebra.IsIntegral.isIntegral (R := L) α
  have : IsScalarTower E L⟮α⟯ M := IsScalarTower.of_algebraMap_eq fun a ↦ rfl
  have H : minpoly E α = minpoly E (AdjoinSimple.gen L α) :=
    minpoly.algebraMap_eq (algebraMap L⟮α⟯ M).injective (AdjoinSimple.gen L α)
  have h : (minpoly E α).natDegree ∣ finrank E L⟮α⟯ := by
    rw [H]
    exact minpoly.degree_dvd (minpoly.ne_zero_iff.mp (H ▸ minpoly.ne_zero hα))
  rw [← finrank_mul_finrank E L L⟮α⟯, hr, IntermediateField.adjoin.finrank hα'] at h
  have hc := Nat.coprime_of_lt_prime (minpoly.natDegree_pos hα).ne' hd (Fact.out : p.Prime)
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hα')
    ((minpoly.monic hα).map _) (minpoly.dvd_map_of_isScalarTower E L α) ?_).symm
  rw [natDegree_map]
  exact Nat.le_of_dvd (minpoly.natDegree_pos hα') (hc.symm.dvd_of_dvd_mul_left h)

/-- A unit separated from the base by distance one remains separated from
all elements of degree less than the residual characteristic. -/
theorem trace_far (hp : ‖(p : E)‖ < 1) (hr : finrank E L = p)
    {z : L} (hf : ∀ x : E, 1 ≤ ‖z - algebraMap E L x‖)
    (α : M) (hd : (minpoly E α).natDegree < p) :
    1 ≤ ‖algebraMap L M z - α‖ := by
  have hα := Algebra.IsIntegral.isIntegral (R := E) α
  have hα' := Algebra.IsIntegral.isIntegral (R := L) α
  let d := (minpoly E α).natDegree
  let x := (-(minpoly E α).nextCoeff) / (d : E)
  have hmin := small_minpoly hr α hd
  have hc := Nat.coprime_of_lt_prime (minpoly.natDegree_pos hα).ne' hd (Fact.out : p.Prime)
  have hn : ‖(d : L)‖ = 1 := by
    rw [← map_natCast (algebraMap E L), norm_algebraMap']
    exact norm_natCast_eq_one_of_coprime hp hc
  have hn' : (d : L) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hT : Algebra.trace L L⟮α⟯ (algebraMap L L⟮α⟯ z - AdjoinSimple.gen L α) =
      (d : L) * (z - algebraMap E L x) := by
    rw [map_sub, Algebra.trace_algebraMap, nsmul_eq_mul, trace_adjoinSimpleGen hα',
      IntermediateField.adjoin.finrank hα', hmin, natDegree_map,
      nextCoeff_map (algebraMap E L).injective, mul_sub]
    unfold x
    rw [map_div₀, map_neg, map_natCast, mul_div_cancel₀ _ hn']
  let _ := spectralNorm.nontriviallyNormedField L L⟮α⟯
  let _ := spectralNorm.normedAlgebra L L⟮α⟯
  have H := norm_trace_le L (algebraMap L L⟮α⟯ z - AdjoinSimple.gen L α)
  rw [hT, norm_mul, hn, one_mul] at H
  apply (hf x).trans (H.trans ?_)
  change spectralNorm L L⟮α⟯ _ ≤ ‖algebraMap L M z - α‖
  rw [NormedAlgebra.norm_eq_spectralNorm L (algebraMap L M z - α)]
  exact le_of_eq (by rw [spectralNorm, spectralNorm, ← minpoly.algebraMap_eq
    (algebraMap L⟮α⟯ M).injective, map_sub, ← IsScalarTower.algebraMap_apply,
    AdjoinSimple.algebraMap_gen])

end ScottishTwentyFive.Eventual.Stable
end
