module

public import LocalPerfectoid.Questions.Q27.Unbounded
public import LocalPerfectoid.Questions.Q27.Challenge

/-! # Nonvanishing for the ordinary integral sheaf -/

public section
namespace ScottishTwentySeven
open TauCeti TauCeti.Huber ScottishThirtyNine.Charts
open scoped ScottishThirtyNine.Charts.Integral

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000

theorem reduced (A : Type) [NormedCommRing A] (hp : IsPowMul (‖·‖ : A → ℝ)) :
    IsReduced A := by
  refine (isReduced_iff_pow_one_lt 2 (by decide)).mpr fun x hx ↦ norm_eq_zero.mp ?_
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [← hp x (by decide : 1 ≤ 2),hx]
  exact norm_zero

theorem unbounded_integral (K A : Type) [NontriviallyNormedField K]
    [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedAlgebra K A] [IsTateRing A] [IsStablyUniform A]
    (hp : IsPowMul (‖·‖ : A → ℝ))
    (h : ∀ c : K, c ≠ 0 → ∃ (d : Aˣ) (y z : A), ‖(d:A)‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
        z^2 = y*(y-d)*z ∧ ∀ w : A, ¬ ‖(↑d⁻¹:A)*(y*w-algebraMap K A c*z)‖ ≤ 1)
    (P : PairOfDefinition A) : ScottishBook.Question27.Unbounded P := by
  refine ⟨sheaf P, fun u hu ↦ ⟨Integral.mult pb P.le_powerBoundedSubring (sheaf P) u,
    fun U z ↦ Integral.mult_apply pb P.le_powerBoundedSubring (sheaf P) u U z,
    unbounded K A hp h P u hu, ?_⟩⟩
  intro hu' z
  exact Integral.torsion pb P.le_powerBoundedSubring (sheaf P) (π := u) hu' 0 z

end ScottishTwentySeven
