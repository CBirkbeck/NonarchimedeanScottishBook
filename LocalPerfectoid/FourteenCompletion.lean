module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.RingTheory.Perfectoid.Field
public import TauCeti.RingTheory.Perfectoid.IsAlgClosed

/-!
# The completion in Problem 14

The completion of the algebraic closure for the extended p-adic norm is
definitionally the field of p-adic complex numbers.
-/

@[expose] public section
noncomputable section

namespace ScottishFourteen
open TauCeti TauCeti.Perfectoid

theorem completion_perfectoid (p : ℕ) [Fact p.Prime] :
    IsPerfectoidField p (UniformSpace.Completion (PadicAlgCl p)) := by
  have h : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends,
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))]
    exact (PadicAlgCl.norm_extends p p).trans_lt Padic.norm_p_lt_one
  exact isPerfectoidField_iff_isPerfectoidTateRing.mpr
    (isPerfectoidTateRing_of_isAlgClosed h)

end ScottishFourteen
