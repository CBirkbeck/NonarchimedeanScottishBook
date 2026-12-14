module

public import LocalPerfectoid.Shared.TameModel
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Problem 37. Independent coordinate derivations of the coefficient field

Over the fraction field of a countable polynomial ring, lift each variable
into the dual numbers by adding the infinitesimal at the chosen coordinate.
The second components give the required family of derivations.
-/

@[expose] public section

noncomputable section

namespace ScottishThirtySeven

open TrivSqZeroExt MvPolynomial
open scoped nonZeroDivisors

abbrev CoordRing := MvPolynomial ℕ (ZMod 2)
abbrev CoordField := FractionRing CoordRing

def coord (i : ℕ) : CoordField := algebraMap CoordRing CoordField (X i)

theorem coord_ne_zero (i : ℕ) : coord i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective CoordRing CoordField)).mpr (X_ne_zero _)

abbrev Dual := TrivSqZeroExt CoordField CoordField

def epsilon (i j : ℕ) : Dual := ⟨coord j, if i = j then 1 else 0⟩

def evalDual (i : ℕ) : CoordRing →+* Dual :=
  eval₂Hom ((algebraMap CoordField Dual).comp ((algebraMap CoordRing CoordField).comp C))
    (epsilon i)

theorem evalDual_X (i j : ℕ) :
    evalDual i (X j) = ⟨coord j, if i = j then 1 else 0⟩ := by
  rw [evalDual, eval₂Hom_X']
  rfl

abbrev proj : Dual →+* CoordField :=
  (fstHom CoordField CoordField CoordField).toRingHom

theorem proj_evalDual (i : ℕ) :
    proj.comp (evalDual i) = algebraMap CoordRing CoordField := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, evalDual, eval₂Hom_C]
    rfl
  · intro j
    rw [RingHom.comp_apply, evalDual_X]
    rfl

theorem unit_evalDual (i : ℕ) (a : CoordRing⁰) :
    IsUnit (evalDual i a) := by
  rw [isUnit_iff_isUnit_fst]
  change IsUnit ((proj.comp (evalDual i)) a)
  rw [proj_evalDual, isUnit_iff_ne_zero,
    map_ne_zero_iff _ (IsFractionRing.injective CoordRing CoordField)]
  exact mem_nonZeroDivisors_iff_ne_zero.mp a.prop

def dualLift (i : ℕ) : CoordField →+* Dual :=
  IsLocalization.lift (unit_evalDual i)

theorem dualLift_fst (i : ℕ) (x : CoordField) : (dualLift i x).fst = x := by
  have h : proj.comp (dualLift i) = RingHom.id CoordField := by
    apply IsFractionRing.ringHom_ext (A := CoordRing)
    intro a
    rw [RingHom.comp_apply, dualLift, IsLocalization.lift_eq,
      ← RingHom.comp_apply, proj_evalDual]
    rfl
  exact DFunLike.congr_fun h x

def coordDeriv (i : ℕ) : CoordField →+ CoordField :=
  { toFun x := (dualLift i x).snd
    map_zero' := by rw [map_zero]; rfl
    map_add' x y := by rw [map_add]; rfl }

theorem coordDeriv_coord (i j : ℕ) :
    coordDeriv i (coord j) = if i = j then 1 else 0 := by
  change (dualLift i (coord j)).snd = _
  rw [coord, dualLift, IsLocalization.lift_eq, evalDual_X]
  rfl

theorem coordDeriv_mul (i : ℕ) (x y : CoordField) :
    coordDeriv i (x*y) = x * coordDeriv i y + y * coordDeriv i x := by
  change (dualLift i (x*y)).snd = _
  rw [map_mul, snd_mul, dualLift_fst, dualLift_fst]
  change x * coordDeriv i y + coordDeriv i x * y = _
  rw [mul_comm (coordDeriv i x)]

end ScottishThirtySeven
