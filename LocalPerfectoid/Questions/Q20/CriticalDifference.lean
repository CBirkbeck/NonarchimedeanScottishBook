module
public import Mathlib.FieldTheory.Separable

/-! # Separation of labelled roots of a separable polynomial -/

@[expose] public section
namespace ScottishTwenty.Critical
open Polynomial

theorem disjoint_roots {S I : Type} [CommRing S] [Fintype I] {a : I → S} {H : S[X]}
    (hs : H.Separable) (he : H = ∏ i, (X - C (a i))) (i j : I) (h : i ≠ j) :
    IsUnit (a i - a j) := by
  classical
  obtain ⟨U, V, hu⟩ := hs
  have hv := congrArg (eval (a i)) hu
  rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), derivative_mul,
    derivative_X_sub_C] at hv
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, sub_self, zero_mul,
    mul_zero, zero_add, add_zero, one_mul, eval_prod] at hv
  have ht : IsUnit (∏ k ∈ Finset.univ.erase i, (a i - a k)) :=
    (IsUnit.mul_iff.mp (show IsUnit (V.eval (a i) * ∏ k ∈ Finset.univ.erase i, (a i - a k)) by
    rw [hv]; exact isUnit_one)).2
  exact IsUnit.prod_iff.mp ht j (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩)

end ScottishTwenty.Critical
