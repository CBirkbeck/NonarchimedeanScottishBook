module
public import LocalPerfectoid.Questions.Q25.ClosureDescent
public import TauCeti.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.RingTheory.Affinoid.ValueGroup
public import TauCeti.RingTheory.Affinoid.Integral.Equation

/-! # Contractivity on geometric base change and the finite stages -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TensorProduct Scalar Polynomial

variable {K C : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField C] [NormedAlgebra K C] [IsUltrametricDist C] [CompleteSpace C]

section Continuous

variable {A B : Type}
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedCommRing B] [NormedAlgebra C B] [IsUltrametricDist B] [CompleteSpace B]
    [Algebra K B] [IsScalarTower K C B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra C B)
    (q : A →ₐ[K] B) (hq : Continuous q)

include hA hB hq in
/-- A continuous map of affinoids across a ground-field extension is
contractive for the two spectral seminorms. -/
theorem contract (x : A) : supSeminorm C (q x) ≤ supSeminorm K x := by
  let := IsTateRing.of_normedAlgebra K A
  let := IsTateRing.of_normedAlgebra C B
  rcases (supSeminorm_nonneg (K := K) x).eq_or_lt with hx | hx
  · rw [← hx]
    exact (hB.supSeminorm_eq_zero_iff.mpr ((hA.supSeminorm_eq_zero_iff.mp hx.symm).map q)).le
  obtain ⟨m, hm, hscale⟩ := hA.exists_supSeminorm_smul_pow_eq_one
  obtain ⟨c, hc⟩ := hscale x hx
  have hm' : m ≠ 0 := by omega
  have hb := hA.isPowerBounded_iff_supSeminorm_le_one.mpr hc.le
  have he := hB.isPowerBounded_iff_supSeminorm_le_one.mp
    (hb.map_of_isTateRing (f := q.toRingHom) hq.continuousAt)
  change supSeminorm C (q ((c : K) • x ^ m)) ≤ 1 at he
  rw [map_smul, map_pow, ← IsScalarTower.algebraMap_smul C (c : K), supSeminorm_smul,
    norm_algebraMap', supSeminorm_pow _ hm'] at he
  rw [supSeminorm_smul, supSeminorm_pow _ hm'] at hc
  by_contra! h
  have hh := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h (supSeminorm_nonneg _) hm')
    (norm_pos_iff.mpr c.ne_zero)
  exact hh.not_ge (he.trans hc.ge)

end Continuous

variable {A B D : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra C B]
    [Algebra K B] [IsScalarTower K C B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra C B)
    (q : A →ₐ[K] B) (hq : ∀ a, supSeminorm C (q a) ≤ supSeminorm K a)

omit [NormedAlgebra K C] [IsScalarTower K C B] in
include hA hB hq in
/-- Integral extension of the source preserves contractivity. -/
theorem contract_integral [CommRing D] [Algebra K D] (hD : IsAffinoidAlgebra K D)
    (i : A →ₐ[K] D) (hi : i.toRingHom.IsIntegral) (r : D →ₐ[K] B)
    (hr : ∀ a, r (i a) = q a) (x : D) :
    supSeminorm C (r x) ≤ supSeminorm K x := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K A D := IsScalarTower.of_algebraMap_eq fun c ↦ (i.commutes c).symm
  have : Algebra.IsIntegral A D := ⟨hi⟩
  obtain ⟨P, hP, hx, hc⟩ := hA.exists_monic_aeval_eq_zero_supSeminorm_coeff_le hD x
  rcases subsingleton_or_nontrivial B with _ | _
  · rw [supSeminorm_eq_zero_of_subsingleton]
    exact supSeminorm_nonneg _
  have he : (P.map q.toRingHom).eval (r x) = 0 := by
    rw [eval_map, show q.toRingHom = r.toRingHom.comp i.toRingHom from
      RingHom.ext fun a ↦ (hr a).symm]
    refine (Polynomial.hom_eval₂ P i.toRingHom r.toRingHom x).symm.trans ?_
    change r (aeval x P) = 0
    rw [hx, map_zero]
  have h := hB.supSeminorm_le_iSup_coeff_rpow_of_eval_eq_zero (hP.map q.toRingHom) he
  rw [hP.natDegree_map] at h
  refine h.trans (Real.iSup_le (fun j ↦ ?_) (supSeminorm_nonneg x))
  rw [coeff_map]
  exact (Real.rpow_one_div_natCast_sub_le_iff (supSeminorm_nonneg _)
    (supSeminorm_nonneg x) j.isLt).mpr ((hq _).trans (hc j))

include hA hB hq in
theorem contract_stage (L : IntermediateField K C) [FiniteDimensional K L]
    (u : L ⊗[K] A) : supSeminorm C (stage q L u) ≤ supSeminorm K u :=
  contract_integral hA hB q hq (hA.of_algHom_finite (embed L) (Scalar.finite L))
    (embed L) (Scalar.finite L).to_isIntegral (stage q L) (stage_embed q L) u

end ScottishTwentyFive.Eventual.Geometric
end
