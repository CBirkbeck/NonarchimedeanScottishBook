module

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real and complex coordinates for Problem 9

The real coordinates map to `X + Y` and `i(X - Y)`. Complex conjugation
together with the exchange of `X` and `Y` fixes every real polynomial. Thus
a real multiplier vanishing along `X = 0` also vanishes along `Y = 0`, but
the complex linear span of the real coordinates contains `X` itself.
-/

noncomputable section
namespace ScottishNine.Coord
open scoped ComplexConjugate

abbrev R := MvPolynomial Bool ℝ
abbrev S := MvPolynomial Bool ℂ

def X : S := MvPolynomial.X false
def Y : S := MvPolynomial.X true

open MvPolynomial (C)

def realMap : R →ₐ[ℝ] S :=
  MvPolynomial.aeval (fun b : Bool => if b then C Complex.I * (X - Y) else X + Y)

scoped instance : Algebra R S := realMap.toRingHom.toAlgebra

scoped instance : IsScalarTower ℝ R S :=
  IsScalarTower.of_algebraMap_eq fun r => (realMap.commutes r).symm

theorem prime_X : Prime X := MvPolynomial.prime_X

theorem prime_Y : Prime Y := MvPolynomial.prime_X

theorem X_ndvd_Y : ¬X ∣ Y := fun h => Bool.false_ne_true (MvPolynomial.X_dvd_X.mp h)

private def swap : S →+* S :=
  MvPolynomial.eval₂Hom (C.comp (starRingEnd ℂ)) (fun b : Bool => if b then X else Y)

private theorem swap_X : swap X = Y := MvPolynomial.eval₂Hom_X' _ _ _

private theorem swap_Y : swap Y = X := MvPolynomial.eval₂Hom_X' _ _ _

private theorem swap_C (z : ℂ) : swap (C z) = C (conj z) := MvPolynomial.eval₂Hom_C _ _ _

private theorem swap_comp : swap.comp (algebraMap R S) = algebraMap R S := by
  change swap.comp realMap.toRingHom = realMap.toRingHom
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      realMap, MvPolynomial.aeval_C]
    change swap (C (r : ℂ)) = C (r : ℂ)
    rw [swap_C, Complex.conj_ofReal]
  · intro b
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      realMap, MvPolynomial.aeval_X]
    cases b <;> simp [swap_X, swap_Y, swap_C, Complex.conj_I] <;> ring

theorem Y_dvd_of_X (r : R) (h : X ∣ algebraMap R S r) : Y ∣ algebraMap R S r := by
  obtain ⟨z, hz⟩ := h
  refine ⟨swap z, ?_⟩
  calc
    _ = swap (algebraMap R S r) := (DFunLike.congr_fun swap_comp r).symm
    _ = _ := by rw [hz, map_mul, swap_X]

theorem map_false : algebraMap R S (MvPolynomial.X false) = X + Y := by
  change realMap (MvPolynomial.X false) = _
  simp [realMap]

theorem map_true : algebraMap R S (MvPolynomial.X true) = Complex.I • (X - Y) := by
  change realMap (MvPolynomial.X true) = _
  simp [realMap, MvPolynomial.smul_eq_C_mul]

theorem exists_linear :
    ∃ (r t : R) (a b : ℂ), X = a • algebraMap R S r + b • algebraMap R S t := by
  refine ⟨MvPolynomial.X false, MvPolynomial.X true, 1/2, (-Complex.I)/2, ?_⟩
  rw [map_false, map_true, ← mul_smul,
    show -Complex.I / 2 * Complex.I = 1 / 2 by
      rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg]]
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ X, ← mul_smul]
  norm_num

theorem XY_max : (Ideal.span ({X,Y} : Set S)).IsMaximal := by
  classical
  have hvar : ({X,Y} : Set S) = MvPolynomial.X '' (Set.univ : Set Bool) := by
    ext z
    simp [X, Y]
  have hker : Ideal.span ({X,Y} : Set S) =
      RingHom.ker (MvPolynomial.constantCoeff : S →+* ℂ) := by
    rw [hvar, MvPolynomial.span_X_image_eq_ker_aeval_ite_mem]
    ext f
    simp only [RingHom.mem_ker, RingHom.coe_coe, Set.compl_univ, Set.notMem_empty,
      ite_false, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_zero'_apply,
      MvPolynomial.algebraMap_eq]
    exact (map_eq_zero_iff _ (MvPolynomial.C_injective Bool ℂ))
  rw [hker]
  exact RingHom.ker_isMaximal_of_surjective _ fun z =>
    ⟨C z, MvPolynomial.constantCoeff_C _ _⟩

end ScottishNine.Coord
