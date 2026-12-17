module

public import LocalPerfectoid.Questions.Q33.RootDigits

/-! # Lower bound on the pure powers by separation of Witt digits -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Roots
open Finset
variable (p : ℕ) [hp : Fact p.Prime] (A : Type) [NormedCommRing A]

theorem repr_sum (n : ℕ) (a : Fin (p ^ n) → A) (i : Fin (p ^ n)) :
    (powerBasis p A).repr (∑ k, term p A n a k) (slot p n i) = a i := by
  rw [sum_term, powerBasis_repr, coeff_incl, atLevel, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_apply_of_injective (slot p n).injective]
  exact congrFun ((basis p A n).repr_sum_self a) i

theorem gauss_term (n : ℕ) (a : Fin (p ^ n) → A) (i : Fin (p ^ n)) :
    gauss p A (term p A n a i) = ‖a i‖ * ‖(p : A)‖ ^ (slot p n i).val := by
  rw [term, ← powerBasis_slot, gauss_mono]

theorem summand_le (n : ℕ) (a : Fin (p ^ n) → A) (i : Fin (p ^ n)) :
    gauss p A (term p A n a i) ≤ gauss p A (∑ k, term p A n a k) := by
  rw [gauss_term]
  have he := term_le p A (∑ k, term p A n a k) (slot p n i)
  rwa [repr_sum] at he

variable (h : 0 < ‖(p : A)‖)
    (sep : ∀ a : Fin p → A, ∀ i : Fin p,
      ‖(p : A)‖ ^ i.val * ‖a i‖ ^ p ≤ ‖∑ j, (p : A) ^ j.val * (a j) ^ p‖)
include h sep

theorem gathered_le (n : ℕ) (a : Fin (p ^ (n + 1)) → A) (i : Fin p) (j : Fin (p ^ n)) :
    gauss p A (term p A (n + 1) a (group p n (i, j))) ^ p ≤
    gauss p A (term p A n (gathered p A n a) j) := by
  rw [gauss_term, gauss_term, mul_pow, ← Real.rpow_mul_natCast h.le, group_weight,
    Real.rpow_add h, Real.rpow_natCast, mul_comm (‖(p : A)‖ ^ (slot p n j).val), ← mul_assoc,
    mul_comm (‖a _‖ ^ p)]
  exact mul_le_mul_of_nonneg_right (sep (fun k ↦ a (group p n (k, j))) i)
    (Real.rpow_nonneg h.le _)

theorem diagonal [IsUltrametricDist A] (n : ℕ) (a : Fin (p ^ (n + 1)) → A) :
    gauss p A (∑ k, term p A (n + 1) a k) ^ p ≤ gauss p A (∑ k, term p A (n + 1) a k ^ p) := by
  obtain ⟨k, _, hk⟩ := exists_max_image (univ : Finset (Fin (p ^ (n + 1))))
    (fun k ↦ gauss p A (term p A (n + 1) a k)) univ_nonempty
  obtain ⟨⟨i, j⟩, rfl⟩ := (group p n).surjective k
  rw [sum_powers]
  exact (pow_le_pow_left₀ (gauss_nonneg p A _) (gauss_sum p A _ _ (gauss_nonneg p A _) hk) p).trans
    ((gathered_le p A h sep n a i j).trans (summand_le p A n _ j))

end ScottishThirtyThree.Roots
end
