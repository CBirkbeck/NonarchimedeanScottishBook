module

public import LocalPerfectoid.Questions.Q26.TwentySixData
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-! # The intersection of the two integral closures

An element integral away from each of two relatively prime elements
is integral. The argument uses scaled minimal polynomials and also
works for inseparable elements of an arbitrary field extension.
-/

namespace ScottishTwentySix

open Polynomial

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]

private theorem unscale (p : R[X]) (s : R)
    (h : ∀ i, s ^ (p.natDegree - i) ∣ p.coeff i) (hm : p.Monic) :
    ∃ q : R[X], q.scaleRoots s = p := by
  choose c hc using h
  let q : R[X] := p.sum fun i _ => monomial i (c i)
  have hq (i : ℕ) : q.coeff i * s ^ (p.natDegree-i) = p.coeff i := by
    unfold q
    rw [coeff_sum,sum_def]
    by_cases hi : i ∈ p.support
    · rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => coeff_monomial_of_ne _ (Ne.symm hj)),
        coeff_monomial_same, mul_comm]
      exact (hc i).symm
    · rw [Finset.sum_eq_zero, zero_mul, notMem_support_iff.mp hi]
      exact fun j hj => coeff_monomial_of_ne _ (ne_of_mem_of_not_mem hj hi).symm
  have hd : q.natDegree = p.natDegree := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      have h' := hq i
      rw [tsub_eq_zero_of_le hi.le, pow_zero, mul_one, coeff_eq_zero_of_natDegree_lt hi] at h'
      exact h'
    · apply le_natDegree_of_ne_zero
      intro he
      have h' := hq p.natDegree
      rw [he,zero_mul,← leadingCoeff,hm] at h'
      exact zero_ne_one h'
  refine ⟨q,?_⟩
  ext i
  rw [coeff_scaleRoots,hd,hq]

variable [IsIntegrallyClosed R] [DecompositionMonoid R] [Module.IsTorsionFree R F]

private theorem recover_integral {x y : R} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : IsRelPrime x y) (z : F) (ha : IsIntegral R (x • z))
    (hb : IsIntegral R (y • z)) : IsIntegral R z := by
  have h : (minpoly R (x • z)).scaleRoots y = (minpoly R (y • z)).scaleRoots x := by
    rw [← IsIntegrallyClosed.minpoly_smul hy ha, ← IsIntegrallyClosed.minpoly_smul hx hb,
      smul_comm]
  have hd : (minpoly R (x • z)).natDegree = (minpoly R (y • z)).natDegree := by
    simpa only [natDegree_scaleRoots] using congrArg natDegree h
  obtain ⟨q,hq⟩ := unscale (minpoly R (x • z)) x (fun i => by
    have he := congrArg (fun p => p.coeff i) h
    simp only [coeff_scaleRoots, ← hd] at he
    apply (IsRelPrime.pow (m := _)
      (n := (minpoly R (x • z)).natDegree-i) hxy).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_left _ _) (minpoly.monic ha)
  refine ⟨q,(monic_scaleRoots_iff x).mp (hq.symm ▸ minpoly.monic ha),?_⟩
  have he := minpoly.aeval R (x • z)
  rw [← hq, scaleRoots_aeval_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx)

omit [IsIntegrallyClosed R] [DecompositionMonoid R] in
private theorem away (F : Type*) [Field F] [Algebra R F] [Module.IsTorsionFree R F]
    (x : R) (hx : x ≠ 0) :
    ∃ U : Subring F, IsIntegrallyClosedIn U F ∧ (integralClosure R F).toSubring ≤ U ∧
      (algebraMap R F x)⁻¹ ∈ U ∧ ∀ z ∈ U, ∃ n : ℕ, IsIntegral R (x^n • z) := by
  let E := Localization.Away x
  have hx' : IsUnit (algebraMap R F x) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R F)).mpr hx)
  let g : E →+* F := IsLocalization.Away.lift x hx'
  let _ := g.toAlgebra
  have : IsScalarTower R E F :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq (S := E) x hx' a).symm
  refine ⟨(integralClosure E F).toSubring,inferInstance,fun z hz => ?_,?_,fun z hz => ?_⟩
  · exact (show IsIntegral R z from hz).tower_top
  · have he : g (IsLocalization.Away.invSelf x) = (algebraMap R F x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [show algebraMap R F x = g (algebraMap R E x) from
        (IsLocalization.Away.lift_eq (S := E) x hx' x).symm,
        ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    rw [← he]
    exact (integralClosure E F).algebraMap_mem _
  · obtain ⟨⟨_,n,rfl⟩,hh⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Submonoid.powers x) (Rₘ := E) z hz
    exact ⟨n,hh⟩

/-- Data in the residue field, to be pulled back to the valuation ring. -/
theorem residue_data (F : Type*) [Field F] [Algebra R F] [Module.IsTorsionFree R F]
    (x y : R) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : IsRelPrime x y)
    (m : Ideal R) [m.IsMaximal] (hmx : x ∈ m) (hmy : y ∈ m) :
    ∃ (S U V : Subring F) (a b : S) (P : Ideal S),
      IsIntegrallyClosedIn S F ∧ IsIntegrallyClosedIn U F ∧ IsIntegrallyClosedIn V F ∧
      S = U ⊓ V ∧ (a : F) ≠ 0 ∧ (b : F) ≠ 0 ∧ (a : F)⁻¹ ∈ U ∧ (b : F)⁻¹ ∈ V ∧
      P.IsPrime ∧ a ∈ P ∧ b ∈ P := by
  obtain ⟨U,hU,hSU,hu,hx'⟩ := away F x hx
  obtain ⟨V,hV,hSV,hv,hy'⟩ := away F y hy
  let D := integralClosure R F
  obtain ⟨P,hP,hPm⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := D) m
  refine ⟨D.toSubring,U,V,algebraMap R D x,algebraMap R D y,P,inferInstance,hU,hV,
    le_antisymm (le_inf hSU hSV) ?_,?_,?_,hu,hv,hP.isPrime,?_,?_⟩
  · rintro z ⟨h1,h2⟩
    obtain ⟨i,hi⟩ := hx' z h1
    obtain ⟨j,hj⟩ := hy' z h2
    exact recover_integral (pow_ne_zero i hx) (pow_ne_zero j hy) hxy.pow z hi hj
  · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R F)).mpr hx
  · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R F)).mpr hy
  · rw [P.over_def m] at hmx
    exact hmx
  · rw [P.over_def m] at hmy
    exact hmy

end ScottishTwentySix
