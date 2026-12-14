module

public import LocalPerfectoid.Questions.Q35.ConcreteObstructionBranch
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Gauss absolute values of translated discs
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction
open Polynomial

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem exists_discGauss (a : K) (ha : ‖a‖ ≤ 1) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ v : K[X] → ℝ, DiscVal v ∧ (∀ b : K, v (X - C b) = max r ‖a - b‖) ∧
      (∀ p, v p = 0 ↔ p = 0) := by
  let w := NormedField.toAbsoluteValue K
  have hw : IsNonarchimedean w := IsUltrametricDist.isNonarchimedean_norm
  let := gaussNorm_isAbsoluteValue hw hr
  have linear (z : K) : gaussNorm w r (X + C z) = max r ‖z‖ := by
    apply le_antisymm
    · refine (isNonarchimedean_gaussNorm w hw hr.le X (C z)).trans ?_
      rw [← monomial_one_one_eq_X, gaussNorm_monomial, map_one, one_mul, pow_one, gaussNorm_C]
      exact le_rfl
    · apply max_le
      · have h := le_gaussNorm w (X + C z) hr.le 1
        rw [coeff_add, coeff_X, coeff_C] at h
        simpa using h
      · have h := le_gaussNorm w (X + C z) hr.le 0
        rw [coeff_add, coeff_X, coeff_C] at h
        simpa [w] using h
  refine ⟨fun p => (p.comp (X+C a)).gaussNorm w r, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, fun p => gaussNorm_nonneg _ _ hr.le, ?_, ?_⟩, ?_, ?_⟩
    · rw [zero_comp, gaussNorm_zero]
    · rw [one_comp, ← C_1, gaussNorm_C, map_one]
    · intro p q
      rw [mul_comp, gaussNorm_mul hw hr]
    · intro p q
      rw [sub_comp, sub_eq_add_neg]
      exact (isNonarchimedean_gaussNorm w hw hr.le _ _).trans (by
        rw [IsAbsoluteValue.abv_neg (gaussNorm w r)])
    · intro z
      rw [C_comp, gaussNorm_C]
      rfl
    · rw [X_comp, linear]
      exact max_le hr' ha
  · intro b
    dsimp only
    rw [sub_comp, X_comp, C_comp, add_sub_assoc, ← map_sub, linear]
  · intro p
    rw [gaussNorm_eq_zero_iff _ _ (fun z h => norm_eq_zero.mp h) hr,
      comp_X_add_C_eq_zero_iff]

end LocalPerfectoid.ScottishBook.Obstruction
