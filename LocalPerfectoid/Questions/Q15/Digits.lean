module
public import LocalPerfectoid.Questions.Q15.Adic
public import LocalPerfectoid.Questions.Q15.Obstruction
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.Domain
public import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Regularity of a primitive Witt vector against p -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open WittVector
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p]
local notation "R" => WittVector p V

theorem witt_p_ne : (p : R) ≠ 0 := fun h ↦
  one_ne_zero (eq_zero_of_p_mul_eq_zero (1 : R) (by rw [h, mul_zero]))

omit [IsDomain V] in
theorem p_dvd_iff (a : R) : (p : R) ∣ a ↔ constantCoeff a = 0 := by
  rw [← RingHom.mem_ker, ker_constantCoeff, Ideal.mem_span_singleton]

theorem regular_p {a : R} (h : constantCoeff a ≠ 0) : Regular (p : R) a := by
  intro z hz
  rw [p_dvd_iff, map_mul] at hz
  exact (p_dvd_iff _).mpr ((mul_eq_zero.mp hz).resolve_left h)

theorem p_regular {a : R} (h : constantCoeff a ≠ 0) : Regular a (p : R) := by
  rintro z ⟨y, hy⟩
  obtain ⟨u, rfl⟩ := regular_p h y ⟨z, hy.symm⟩
  rw [mul_left_comm] at hy
  exact ⟨u, mul_left_cancel₀ witt_p_ne hy⟩

omit [IsDomain V] in
theorem unit_reduction {a : R} (hu : IsUnit (constantCoeff a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := constantCoeff_surjective p (↑hu.unit⁻¹ : V)
  have hc : (p : R) ∣ a * b - 1 := by
    rw [p_dvd_iff, map_sub, map_mul, hb, map_one, sub_eq_zero]; exact Units.mul_inv hu.unit
  obtain ⟨w, hw⟩ := hc
  have h := unit_adjust (p : R) w
  rw [← hw, sub_add_cancel] at h
  exact isUnit_of_mul_isUnit_left h

namespace Obstruction

variable (D : Obstruction p V)

/-- Linear factors in the two Witt witnesses. -/
def factor (i : ℕ) : R := teichmuller p (D.a i) - p

omit [IsDomain V] [PerfectRing V p] in
@[simp] theorem factor_reduce (i : ℕ) : constantCoeff (D.factor i) = D.a i := by
  rw [factor, map_sub, map_natCast, CharP.cast_eq_zero V p, sub_zero]
  rfl

omit [IsDomain V] [PerfectRing V p] in
theorem factor_ne (i : ℕ) : D.factor i ≠ 0 := by
  intro h
  apply D.a_ne i
  rw [← D.factor_reduce, h, map_zero]

end Obstruction
end ScottishFifteen
end
