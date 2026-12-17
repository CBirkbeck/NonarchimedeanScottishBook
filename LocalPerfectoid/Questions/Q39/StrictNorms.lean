module

public import LocalPerfectoid.Questions.Q39.FiniteNorms
public import LocalPerfectoid.Questions.Q39.UnitBound
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.WeaklyStable
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniqueFactorization
import TauCeti.RingTheory.Affinoid.MinimalPolynomial
import TauCeti.RingTheory.Affinoid.NoetherNormalization

/-! # A finite family realizing the supremum norm on a strict affinoid

Use the Gauss fraction field of a Noether normalization on each minimal
component. All the resulting seminorms are nonzero on regular elements.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic.Boundary
open TauCeti Huber Polynomial
open scoped nonZeroDivisors

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

include hA in
theorem domain_spectrum [IsDomain A] :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (v : ι → MulRingSeminorm A),
      (∀ i, IsNonarchimedean (v i)) ∧ (∀ i x, x ≠ 0 → v i x ≠ 0) ∧
      ∀ x, supSeminorm K x = ⨆ i, v i x := by
  obtain ⟨n,g,hg,hf⟩ := hA.exists_finite_injective
  let T := Affinoid.Tate K n
  let := g.toRingHom.toAlgebra
  have : IsScalarTower K T A := IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have : Module.Finite T A := hf
  have : Algebra.IsIntegral T A := Algebra.IsIntegral.of_finite T A
  have : FaithfulSMul T A := (faithfulSMul_iff_algebraMap_injective T A).mpr hg
  let F := MvPowerSeries.GaussFractionField (Fin n) K (fun _ ↦ 1)
  let L := FractionRing A
  have hTL : Function.Injective (algebraMap T L) := by
    rw [IsScalarTower.algebraMap_eq T A L]
    exact (IsFractionRing.injective A L).comp hg
  let : Algebra F L := (IsFractionRing.lift hTL).toAlgebra
  have : IsScalarTower T F L := IsScalarTower.of_algebraMap_eq (R := T) (S := F)
    (A := L) fun t ↦ (IsFractionRing.lift_algebraMap hTL t).symm
  have : FiniteDimensional F L := Module.Finite.of_isLocalization T A (nonZeroDivisors T)
  have hnt : ∃ x : F, 1 < ‖x‖ := by
    obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm K
    refine ⟨algebraMap T F (algebraMap K T x),?_⟩
    rwa [MvPowerSeries.norm_algebraMap_gaussFractionField,norm_algebraMap']
  let : NontriviallyNormedField F := { (inferInstance : NormedField F) with non_trivial := hnt }
  obtain ⟨ι,hi,hn,v,hv,he⟩ := finite_norms F L
  refine ⟨ι,hi,hn,fun i ↦ pull (algebraMap A L) (v i),fun i ↦ pull_ultra _ (hv i),?_,?_⟩
  · intro i x hx
    have h : algebraMap A L x ≠ 0 := fun h ↦ hx ((IsFractionRing.injective A L)
      (h.trans (map_zero _).symm))
    change v i (algebraMap A L x) ≠ 0
    intro hz
    have ht := congrArg (v i) (mul_inv_cancel₀ h)
    rw [map_mul,hz,zero_mul,map_one] at ht
    exact zero_ne_one ht
  intro x
  refine Eq.trans ?_ (he (algebraMap A L x))
  have hx := Algebra.IsIntegral.isIntegral (R := T) x
  have : Nonempty (Fin (minpoly T x).natDegree) := ⟨⟨0,minpoly.natDegree_pos hx⟩⟩
  rw [spectralNorm,minpoly.isIntegrallyClosed_eq_field_fractions _ L hx,spectralValue]
  refine le_antisymm ?_ ?_
  · rw [hA.supSeminorm_eq_iSup_minpoly_coeff_rpow (A := T) x]
    apply ciSup_le
    intro i
    refine le_trans ?_ (le_ciSup (spectralValueTerms_bddAbove _) i.val)
    rw [spectralValueTerms,(minpoly.monic hx).natDegree_map,ite_eq_left i.isLt,Polynomial.coeff_map,
      MvPowerSeries.norm_algebraMap_gaussFractionField,MvPowerSeries.supSeminorm_eq_norm]
  apply ciSup_le
  intro i
  rw [spectralValueTerms,(minpoly.monic hx).natDegree_map]
  split_ifs with hi'
  · rw [Polynomial.coeff_map,MvPowerSeries.norm_algebraMap_gaussFractionField,
      ← MvPowerSeries.supSeminorm_eq_norm,hA.supSeminorm_eq_iSup_minpoly_coeff_rpow (A := T) x]
    exact le_ciSup (f := fun j : Fin (minpoly T x).natDegree ↦
      supSeminorm K ((minpoly T x).coeff j) ^
        (1 / ((minpoly T x).natDegree - j : ℝ))) (Set.finite_range _).bddAbove ⟨i,hi'⟩
  exact supSeminorm_nonneg x

include hA in
/-- Finitely many multiplicative seminorms simultaneously compute the
supremum seminorm on every element, allowing nilpotents. -/
theorem strict_spectrum [Nontrivial A] :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (v : ι → MulRingSeminorm A),
      (∀ i, IsNonarchimedean (v i)) ∧ (∀ i x, x ∈ A⁰ → v i x ≠ 0) ∧
      ∀ x, supSeminorm K x = ⨆ i, v i x := by
  have := hA.isNoetherianRing
  have : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  have : Nonempty (minimalPrimes A) := Ideal.nonempty_minimalPrimes bot_ne_top
  have h (q : minimalPrimes A) :
      ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (v : ι → MulRingSeminorm (A ⧸ q.val)),
        (∀ i, IsNonarchimedean (v i)) ∧ (∀ i x, x ≠ 0 → v i x ≠ 0) ∧
        ∀ x, supSeminorm K x = ⨆ i, v i x := by
    have : q.val.IsPrime := q.property.1.1
    exact domain_spectrum (hA.quotient q.val)
  choose ι hi hn v hv hh he using h
  let V (a : Σ q, ι q) := pull (Ideal.Quotient.mk a.1.val) (v a.1 a.2)
  have : Nonempty (Σ q, ι q) := ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  refine ⟨_,inferInstance,inferInstance,V,fun a ↦ pull_ultra _ (hv _ _),?_,?_⟩
  · rintro ⟨q,i⟩ x hx
    exact hh q i _ fun hq ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
      (Ideal.Quotient.eq_zero_iff_mem.mp hq) q.property hx
  intro x
  apply le_antisymm
  · obtain ⟨q,hq,hq'⟩ := hA.exists_mem_minimalPrimes_supSeminorm_eq x
    rw [←hq',he ⟨q,hq⟩]
    exact ciSup_le fun i ↦ le_ciSup (f := fun a ↦ V a x)
      (Set.finite_range _).bddAbove ⟨⟨q,hq⟩,i⟩
  apply ciSup_le
  rintro ⟨q,i⟩
  refine le_trans ?_ (hA.supSeminorm_map_le (hA.quotient q.val)
    (Ideal.Quotient.mkₐ K q.val) x)
  rw [he q]
  exact le_ciSup (f := fun a ↦ v q a (Ideal.Quotient.mk q.val x))
    (Set.finite_range _).bddAbove i

end ScottishThirtyNine.Charts.Intrinsic.Boundary
end
