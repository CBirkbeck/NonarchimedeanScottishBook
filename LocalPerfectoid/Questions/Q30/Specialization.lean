module

public import LocalPerfectoid.Questions.Q30.OrdinaryDimension
public import LocalPerfectoid.Questions.Q30.Point

/-!
# Nonunits at rational radii of a Laurent annulus

Specialization at any rational point q annihilates the nonzero element
1 - π^num T^den. The ordinary rational annulus has dimension exactly
one even at a singleton. For the graph algebra use q = 1, where the
monomial πT has a horizontal lift.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open UniformSpace IntegralGenerators

namespace RationalRadius
variable {k : Type} [Field k] {l r : ℝ} (q : ℚ)

/-- Substitute π = S^den and T = S^(-num) in a finite Laurent polynomial. -/
def substitute : Exp →+ Exp where
  toFun i := (0, i.1 * (q.den : ℤ) - i.2 * q.num)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]
    exact Prod.ext rfl (by dsimp; ring)

def s := -(q.den : ℝ)⁻¹

theorem weights (z : Exp) : W (s q) (s q) (substitute q z) = wt q z := by
  simp only [W, max_self, wt, substitute, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [← scaled]
  congr 1
  unfold s
  have : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  field_simp
  ring

def evaluate : Poly k l r →+* Poly k (s q) (s q) :=
  AddMonoidAlgebra.mapDomainRingHom k (substitute q)

theorem evaluate_le (hl : l ≤ q) (hr : (q : ℝ) ≤ r) (y : Poly k l r) :
    ‖evaluate q y‖ ≤ ‖y‖ := by
  apply size_le (nonneg y)
  intro i hi
  change (cf y).mapDomain (substitute q) i ≠ 0 at hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hi))
  rw [weights]
  exact (wt_le hl hr _).trans (term_le y j (Finsupp.mem_support_iff.mp hj))

theorem nonunit (k : Type) [Field k] (hl : l ≤ q) (hr : (q : ℝ) ≤ r) :
    let z : R k l r := 1 - term (q.num, q.den) 1
    z ≠ 0 ∧ ¬IsUnit z := by
  have hc : Continuous (evaluate (k := k) (l := l) (r := r) q) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun y ↦ by
      rw [one_mul]
      exact evaluate_le q hl hr y
  let f := Completion.mapRingHom _ hc
  let j : Exp := (q.num, q.den)
  have hn : j ≠ 0 := fun h ↦ (Nat.cast_ne_zero (R := ℤ)).mpr q.den_pos.ne' (congrArg Prod.snd h)
  have hv : substitute q j = 0 := by simp [substitute, j, mul_comm]
  have h1 : (term 0 1 : R k l r) = 1 := Completion.coe_one _
  have he : f (term j 1) = 1 := by
    unfold f term
    rw [Completion.mapRingHom_coe]
    have hh : evaluate q (mono j 1 : Poly k l r) = mono 0 1 := by
      rw [← hv]
      exact AddMonoidAlgebra.mapDomain_single (f := substitute q)
    rw [hh]
    exact Completion.coe_one _
  constructor
  · intro h
    have ht : term j 1 = (1 : R k l r) := (sub_eq_zero.mp h).symm
    rw [← h1, term, term, Completion.coe_inj] at ht
    have ht' := congrArg (fun y : Poly k l r ↦ cf y j) ht
    simp [cf_mono, hn.symm] at ht'
  intro h
  have : Nontrivial (R k (s q) (s q)) := NormOneClass.nontrivial
  have hh := h.map f
  change IsUnit (f (1 - term j 1)) at hh
  rw [map_sub, map_one, he, sub_self] at hh
  exact hh.ne_zero rfl

end RationalRadius

theorem ordinary_dimension_eq (k : Type) [Field k] (l r : ℚ) (hlr : l ≤ r) :
    ringKrullDim (R k (l : ℝ) (r : ℝ)) = 1 := by
  have := ordinary_domain k (Rat.cast_le.mpr hlr)
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    exact ordinary_dimension k l r hlr
  by_contra! h
  have h' : ringKrullDim (R k (l : ℝ) (r : ℝ)) ≤ 0 := Order.le_of_lt_succ h
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h'
  obtain ⟨hz, hu⟩ := RationalRadius.nonunit l k le_rfl (Rat.cast_le.mpr hlr)
  exact hu (isUnit_iff_exists_inv.mpr (Ring.KrullDimLE.isField_of_isDomain.mul_inv_cancel hz))

open Graph Radii
variable {F : Type} [Field F]

/-- The graph element 1 - πT. -/
def innerEquation (F : Type) [Field F] : A F :=
  1 - Graph.pure (term (1, 1) 1) (fun i ↦ test_const i _)

theorem scalar_innerEquation : scalar (tests F) (innerEquation F) = 1 - term (1, 1) 1 := by
  rw [innerEquation, map_sub, map_one]
  rfl

theorem innerEquation_test :
    scalar (tests F) (innerEquation F) ≠ 0 ∧ ¬IsUnit (scalar (tests F) (innerEquation F)) := by
  rw [scalar_innerEquation]
  have h : a ≤ ((1 : ℚ) : ℝ) := by simp [a]
  have h' : ((1 : ℚ) : ℝ) ≤ b := by simpa [a] using a_le_b
  simpa using RationalRadius.nonunit 1 (Residue F) h h'

theorem innerEquation_ne_zero : innerEquation F ≠ 0 :=
  fun h ↦ (innerEquation_test (F := F)).1 (by rw [h, map_zero])

theorem innerEquation_nonunit : ¬IsUnit (innerEquation F) :=
  fun h ↦ (innerEquation_test (F := F)).2 (h.map (scalar (tests F)))

theorem not_field (F : Type) [Field F] : ¬IsField (A F) := by
  intro h
  exact innerEquation_nonunit (isUnit_iff_exists_inv.mpr (h.mul_inv_cancel innerEquation_ne_zero))

theorem one_le_dimension (F : Type) [Field F] : 1 ≤ ringKrullDim (A F) := by
  have := domain (F := F)
  by_contra! h
  have h' : ringKrullDim (A F) ≤ 0 := Order.le_of_lt_succ h
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h'
  exact not_field F Ring.KrullDimLE.isField_of_isDomain

end ScottishThirty.Annulus
end
