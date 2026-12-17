module
public import LocalPerfectoid.Questions.Q27.Cover

/-! # The integral cocycle on the intersection of the two rational opens -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven.Geometry
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open CategoryTheory TopologicalSpace UniformSpace Opposite ScottishThirtyNine.Charts
open scoped Classical

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [T0Space A] [CompleteSpace A] [IsTateRing A]
    (P : PairOfDefinition A)

local notation "O" => powerBoundedSubring A

variable {y z : A} (d : Aˣ)
    (rel : z ^ 2 = y * (y - d) * z)

include rel in
theorem on_outer {U : Opens (spa O)} (hu : IsUnit (g P U y)) :
    ∃ x : Sec P U, g P U y * x = g P U z ∧ x ^ 2 = (g P U y - g P U d) * x := by
  obtain ⟨x, hx⟩ : ∃ x : Sec P U, g P U y * x = g P U z :=
    ⟨↑hu.unit⁻¹ * g P U z, by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  refine ⟨x, hx, (hu.pow 2).mul_left_cancel ?_⟩
  have h := congrArg (g P U) rel
  rw [map_pow, map_mul, map_mul, map_sub, ← hx] at h
  rw [← mul_pow]
  exact h.trans (by ring)

theorem on_inner (hy : y ∈ O) (hd : (d : A) ∈ O) (hr : z ^ 2 = y * (y - d) * z) :
    g P (inner y d) ((↑d⁻¹ : A) * z) ∈ Plus P (inner y d) := by
  let U := inner y d
  have h : g P U ((↑d⁻¹ : A) * y * (y - d)) ∈ Plus P U := by
    rw [map_mul, map_sub]
    exact Subring.mul_mem _ (inner_ratio P y d)
      (Subring.sub_mem _ (g_mem P U hy) (g_mem P U hd))
  apply quad_mem P U h
  rw [← map_mul, ← map_pow, mul_pow, hr]
  exact congrArg (g P U) (by ring)

theorem on_overlap {U : Opens (spa O)} (x : Sec P U)
    (hx : x ^ 2 = (g P U y - g P U d) * x) :
    g P (U ⊓ inner y d) (↑d⁻¹ : A) * restrict P inf_le_left x ∈ Plus P (U ⊓ inner y d) := by
  let W := U ⊓ inner y d
  have h : g P W ((↑d⁻¹ : A) * y) ∈ Plus P W := by
    rw [← on_g P (show W ≤ inner y d from inf_le_right)]
    exact res_mem P _ (inner_ratio P y d)
  have hk : g P W (↑d⁻¹ : A) * (g P W y - g P W d) ∈ Plus P W := by
    rw [mul_sub, ← map_mul, ← map_mul, Units.inv_mul, map_one]
    exact Subring.sub_mem _ h (Subring.one_mem _)
  apply quad_mem P W hk
  rw [mul_pow, ← map_pow (restrict P (show W ≤ U from inf_le_left)), hx,
    map_mul (restrict P _), map_sub (restrict P _), on_g, on_g]
  ring

end ScottishTwentySeven.Geometry
end
