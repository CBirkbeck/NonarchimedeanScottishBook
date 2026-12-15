module

public import LocalPerfectoid.Questions.Q30.ThirtyConstruction
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! # The algebraic part of the coefficient construction for Problem 30

Assign arbitrary tangent components to independent variables. Nonzero
denominators retain nonzero scalar component, giving an evaluation of
the entire rational function field into the dual numbers. No continuity
of differentiation on the scalar field is used.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Rational
open TrivSqZeroExt MvPolynomial
open scoped nonZeroDivisors
variable {σ F K : Type} [Field F] [CommRing K]

abbrev RatField (σ F : Type) [Field F] := FractionRing (MvPolynomial σ F)

variable (r : RatField σ F →+* K) (w : σ → K)

def scalar : MvPolynomial σ F →+* K :=
  r.comp (algebraMap _ _)

def tangent (a : σ) : TrivSqZeroExt K K := (scalar r (X a), w a)

def poly : MvPolynomial σ F →+* TrivSqZeroExt K K :=
  eval₂Hom ((inlHom K K).comp ((scalar r).comp C)) (tangent r w)

lemma fst_poly (x : MvPolynomial σ F) : (poly r w x).fst = scalar r x := by
  have h : (fstHom K K K).toRingHom.comp (poly r w) = scalar r := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change (poly r w (C a)).fst = _
      rw [poly, eval₂Hom_C]
      rfl
    · intro i
      change (poly r w (X i)).fst = _
      rw [poly, eval₂Hom_X']
      rfl
  exact DFunLike.congr_fun h x

theorem unit (x : (MvPolynomial σ F)⁰) : IsUnit (poly r w x.val) := by
  rw [isUnit_iff_isUnit_fst, fst_poly]
  have h : algebraMap _ (RatField σ F) x.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp x.property)
  exact (isUnit_iff_ne_zero.mpr h).map r

def lift : RatField σ F →+* TrivSqZeroExt K K :=
  IsLocalization.lift (unit r w)

lemma fst_lift (x : RatField σ F) : (lift r w x).fst = r x := by
  have h : (fstHom K K K).toRingHom.comp (lift r w) = r := by
    apply IsLocalization.ringHom_ext (MvPolynomial σ F)⁰
    apply RingHom.ext
    intro a
    change (lift r w (algebraMap _ _ a)).fst = _
    rw [lift, IsLocalization.lift_eq, fst_poly]
    rfl
  exact DFunLike.congr_fun h x

def diff : RatField σ F →+ K :=
  (sndHom K K).toAddMonoidHom.comp (lift r w).toAddMonoidHom

theorem leibniz (x y : RatField σ F) :
    diff r w (x * y) = r x * diff r w y + r y * diff r w x := by
  change (lift r w (x * y)).snd = _
  rw [map_mul]
  change (lift r w x).fst * (lift r w y).snd + (lift r w x).snd * (lift r w y).fst = _
  rw [fst_lift, fst_lift, mul_comm _ (r y)]
  rfl

theorem diff_X (a : σ) :
    diff r w (algebraMap _ (RatField σ F) (X a : MvPolynomial σ F)) = w a := by
  change (lift r w _).snd = _
  rw [lift, IsLocalization.lift_eq, poly, eval₂Hom_X']
  rfl

theorem diff_C (a : F) :
    diff r w (algebraMap _ (RatField σ F) (C a : MvPolynomial σ F)) = 0 := by
  change (lift r w _).snd = _
  rw [lift, IsLocalization.lift_eq, poly, eval₂Hom_C]
  rfl

end ScottishThirty.Rational
end
