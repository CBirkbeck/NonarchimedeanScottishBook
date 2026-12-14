module

public import LocalPerfectoid.Questions.Q05.FivePadic
public import LocalPerfectoid.Questions.Q05.FiveCoreReduced
public import LocalPerfectoid.Questions.Q05.FivePositive
public import LocalPerfectoid.Questions.Q05.FiveChartMatch

@[expose] public section
namespace ScottishFive
open scoped nonZeroDivisors TensorProduct
open Polynomial TauCeti.Huber UniformSpace ScottishNine
noncomputable section

namespace TateModel

variable (p : ℕ) (H : Type*) [CommRing H] (hp : (p : H) ∈ nonZeroDivisors H)

include hp

theorem stable_of_controlled (h : ∀ (T : Finset H) (s : H), Controlled p (chart T s)) :
    IsStablyUniform (Completion (TateModel p H)) :=
  (complete_uniform_iff p H).mpr
    (uniformCharts_of_controlled H p hp (pair p H) (pair_ring p H) (pair_ideal p H) h)

theorem not_stable_of_not_controlled (T : Finset H) (s : H)
    (ht : (p : H) ∈ T) (h : ¬ Controlled p (chart T s)) :
    ¬ IsStablyUniform (Completion (TateModel p H)) := fun he ↦
  not_uniformCharts_of_not_controlled H p hp (pair p H) (pair_ring p H) (pair_ideal p H)
    T s ht h ((complete_uniform_iff p H).mp he)

theorem not_stable_of_pChart (w : H) (h : ¬ Controlled p (pChart p w)) :
    ¬ IsStablyUniform (Completion (TateModel p H)) := by
  classical
  exact not_stable_of_not_controlled p H hp {w,(p:H)} (p:H) (by simp) h

end TateModel

variable (p : ℕ) [Fact p.Prime]

theorem polynomial_p_regular : (p : ℤ[X]) ∈ nonZeroDivisors _ :=
  mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

theorem branch_p_regular : (p : BranchBase iterPoly) ∈ nonZeroDivisors _ := by
  apply pull_nonZeroDivisors (BranchBase iterPoly).subtype Subtype.val_injective
  have hp := polynomial_p_regular p
  rw [mem_nonZeroDivisors_iff_right] at *
  intro z h
  refine Prod.ext (hp _ (congrArg (fun w : ℤ[X] × (ℕ → ℤ[X]) => w.1) h)) ?_
  exact funext fun i => hp _ (congrArg (fun w : ℤ[X] × (ℕ → ℤ[X]) => w.2 i) h)

abbrev branchAlgebra := Completion (TateModel p (BranchBase iterPoly))

theorem branch_stable : IsStablyUniform (branchAlgebra p) :=
  TateModel.stable_of_controlled p _ (branch_p_regular p)
    (five_positive p (polynomial_p_regular p) _ (iterPoly_power_coprime p))

def branchIntegralEquiv : AdicCompletion (Ideal.span {(p : BranchBase iterPoly)})
    (BranchBase iterPoly) ≃+* powerBoundedSubring (branchAlgebra p) :=
  TateModel.integralEquiv p _ (branch_p_regular p) (branch_p_saturated p)


end
end ScottishFive
