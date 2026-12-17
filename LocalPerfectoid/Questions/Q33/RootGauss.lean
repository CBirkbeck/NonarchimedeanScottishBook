module

public import LocalPerfectoid.Questions.Q33.RootMul
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Ultra

/-! # The weighted Gauss norm on the root tower -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Roots
open Finset IsUltrametricDist

variable (p : ℕ) [hp : Fact p.Prime] (A : Type) [NormedCommRing A]

def gauss (x : D0 p A) : ℝ :=
  let c := (powerBasis p A).repr x
  (insert 0 c.support).sup' (insert_nonempty _ _) fun r ↦ ‖c r‖ * ‖(p : A)‖ ^ r.val

theorem attains (x : D0 p A) :
    ∃ r : Index p, gauss p A x = ‖(powerBasis p A).repr x r‖ * ‖(p : A)‖ ^ r.val := by
  obtain ⟨r, _, h⟩ := exists_mem_eq_sup'
    (insert_nonempty (0 : Index p) ((powerBasis p A).repr x).support)
    (fun r ↦ ‖(powerBasis p A).repr x r‖ * ‖(p : A)‖ ^ r.val)
  exact ⟨r, h⟩

theorem gauss_nonneg (x : D0 p A) : 0 ≤ gauss p A x := by
  obtain ⟨r, h⟩ := attains p A x
  rw [h]
  exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem term_le (x : D0 p A) (r : Index p) :
    ‖(powerBasis p A).repr x r‖ * ‖(p : A)‖ ^ r.val ≤ gauss p A x := by
  by_cases h : (powerBasis p A).repr x r = 0
  · rw [h, norm_zero, zero_mul]
    exact gauss_nonneg p A _
  exact le_sup' (fun i ↦ ‖(powerBasis p A).repr x i‖ * ‖(p : A)‖ ^ i.val)
    (mem_insert_of_mem (Finsupp.mem_support_iff.mpr h))

theorem gauss_zero : gauss p A 0 = 0 := by
  obtain ⟨r, h⟩ := attains p A 0
  rw [h, map_zero, Finsupp.zero_apply, norm_zero, zero_mul]

theorem gauss_mono (a : A) (r : Index p) :
    gauss p A (a • powerBasis p A r) = ‖a‖ * ‖(p : A)‖ ^ r.val := by
  apply le_antisymm
  · obtain ⟨s, h⟩ := attains p A (a • powerBasis p A r)
    rw [h, map_smul, Module.Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_apply]
    split
    · subst s
      exact le_rfl
    rw [norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_eq_same]
    using term_le p A (a • powerBasis p A r) r

theorem gauss_algebraMap (a : A) : gauss p A (algebraMap A (D0 p A) a) = ‖a‖ := by
  rw [Algebra.algebraMap_eq_smul_one, ← powerBasis_zero p A, gauss_mono,
    zero_val, Real.rpow_zero, mul_one]

theorem proj_le (x : D0 p A) : ‖proj p A x‖ ≤ gauss p A x := by
  rw [proj_eq_coeff]
  simpa only [zero_val, Real.rpow_zero, mul_one] using term_le p A x 0

theorem expand (x : D0 p A) : (∑ r ∈ ((powerBasis p A).repr x).support,
    (powerBasis p A).repr x r • powerBasis p A r) = x := by
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum]
    using (powerBasis p A).linearCombination_repr x

variable [IsUltrametricDist A]

theorem gauss_add (x y : D0 p A) :
    gauss p A (x + y) ≤ max (gauss p A x) (gauss p A y) := by
  obtain ⟨r, h⟩ := attains p A (x + y)
  rw [h, map_add, Finsupp.add_apply]
  have hn := Real.rpow_nonneg (norm_nonneg (p : A)) r.val
  refine (mul_le_mul_of_nonneg_right (norm_add_le_max _ _) hn).trans ?_
  rw [max_mul_of_nonneg _ _ hn]
  exact max_le_max (term_le p A x r) (term_le p A y r)

theorem gauss_sum {ι : Type} (s : Finset ι) (f : ι → D0 p A) {C : ℝ}
    (hc : 0 ≤ C) (hf : ∀ i ∈ s, gauss p A (f i) ≤ C) :
    gauss p A (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, gauss_zero]; exact hc
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (gauss_add p A _ _).trans (max_le (hf a (mem_insert_self _ _))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi)))

end ScottishThirtyThree.Roots
end
