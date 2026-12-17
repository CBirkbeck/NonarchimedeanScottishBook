module
public import LocalPerfectoid.Questions.Q27.Cocycle
public import LocalPerfectoid.Questions.Q27.Cohomology
import Mathlib.Tactic.LinearCombination

/-! # An annihilator of integral cohomology forces a global approximation -/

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

open scoped ScottishThirtyNine.Charts.Integral
variable [IsStablyUniform A]

/-- The obstruction tests a congruence in the original algebra. -/
theorem approximation (y z : A) (d : Aˣ) (hy : y ∈ O) (hd : (d : A) ∈ O)
    (rel : z ^ 2 = y * (y - d) * z) (t : O)
    (hk : ∀ c : H1 P, t • c = 0) :
    ∃ w : A, (↑d⁻¹ : A) * (y * w - t * z) ∈ O := by
  let U := outer y d
  let V := inner y d
  let W := U ⊓ V
  have hcov : U ⊔ V = ⊤ := cover y d
  obtain ⟨x, hx, he⟩ := on_outer P d rel (outer_unit P y d)
  let i : W ≤ U := inf_le_left
  let j : W ≤ V := inf_le_right
  let c := g P W (↑d⁻¹ : A) * restrict P i x
  have hc : c ∈ Plus P W := on_overlap P d x he
  obtain ⟨a, ha, b, hb, hab⟩ := ScottishTwentySeven.split P t hk U V hcov c hc
  change g P W (t : A) * c = restrict P i a - restrict P j b at hab
  have agree : restrict P i (g P U t * x - g P U d * a) =
      restrict P j (-(g P V d * b)) := by
    rw [map_sub, map_mul, map_mul, on_g, on_g, map_neg, map_mul, on_g]
    have h := congrArg (fun v ↦ g P W d * v) hab
    dsimp only [c] at h
    rw [← mul_assoc, mul_comm (g P W d), mul_assoc, ← mul_assoc (g P W d),
      ← map_mul, Units.mul_inv, map_one, one_mul, mul_sub] at h
    linear_combination h
  obtain ⟨w, hU, hV⟩ := glue P U V hcov _ _ agree
  change g P U w = g P U t * x - g P U d * a at hU
  change g P V w = -(g P V d * b) at hV
  refine ⟨w, plus_of_cover P U V hcov _ ?_ ?_⟩
  · change g P U _ ∈ Plus P U
    have h1 : g P U (↑d⁻¹ : A) * g P U d = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h : g P U ((↑d⁻¹ : A) * (y * w - t * z)) = -(g P U y * a) := by
      simp only [map_mul, map_sub, hU]
      change g P U y * x = g P U z at hx
      rw [← hx]
      linear_combination -(g P U y * a) * h1
    rw [h]
    exact Subring.neg_mem _ (Subring.mul_mem _ (g_mem P U hy) ha)
  · change g P V _ ∈ Plus P V
    have h1 : g P V (↑d⁻¹ : A) * g P V d = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h : g P V ((↑d⁻¹ : A) * (y * w - t * z)) =
        -(g P V y * b) - g P V t * g P V ((↑d⁻¹ : A) * z) := by
      simp only [map_mul, map_sub, hV]
      linear_combination -(g P V y * b) * h1
    rw [h]
    exact Subring.sub_mem _ (Subring.neg_mem _ (Subring.mul_mem _ (g_mem P V hy) hb))
      (Subring.mul_mem _ (g_mem P V t.property) (on_inner P d hy hd rel))

end ScottishTwentySeven.Geometry
end
