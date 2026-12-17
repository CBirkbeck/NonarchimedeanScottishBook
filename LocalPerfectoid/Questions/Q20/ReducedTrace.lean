module
public import LocalPerfectoid.Questions.Q20.KummerTrace
import Mathlib.Tactic.Ring

/-! # The trace contraction of a Kummer divided difference -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer
open Finset Algebra

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (b : PowerBasis A B)
    {p : ℕ} (hd : b.dim = p) {u : A} (hu : b.gen ^ p = algebraMap A B u)
local notation "ι" => algebraMap A B

include hd hu in
lemma off_diagonal_trace {r : ℕ} (hr : 0 < r) (hr' : r < p + p) (he : r ≠ p) :
    trace A B (b.gen ^ r) = 0 := by
  rcases lt_or_gt_of_ne he with h | h
  · exact trace_pow_zero b hd hu hr h
  rw [← Nat.add_sub_of_le h.le, pow_add, hu, ← Algebra.smul_def, map_smul,
    trace_pow_zero b hd hu (by omega) (by omega), smul_zero]

include hd hu in
lemma divider_trace_monomial (a : A) {k : ℕ} (hk : k < p) :
    ∑ i ∈ range p,
      b.gen ^ i * ι (trace A B (b.gen ^ (p - 1 - i) * (b.gen * (a • b.gen ^ k)))) =
    (p : B) * ι u * (a • b.gen ^ k) := by
  have h (i : ℕ) (hi : i ∈ range p) :
      trace A B (b.gen ^ (p - 1 - i) * (b.gen * (a • b.gen ^ k))) =
      a * trace A B (b.gen ^ (p - i + k)) := by
    rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, ← pow_succ, ← pow_add, map_smul, smul_eq_mul,
      show p - 1 - i + 1 + k = p - i + k by rw [mem_range] at hi; omega]
  rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
  · rw [h _ (mem_range.mpr hk), Nat.sub_add_cancel hk.le, hu, trace_scalar b hd, map_mul, map_mul,
      map_natCast, Algebra.smul_def]
    ring
  · intro i hi hne
    rw [h i hi]
    rw [mem_range] at hi
    rw [off_diagonal_trace b hd hu (by omega) (by omega) (by omega), mul_zero, map_zero, mul_zero]

include hd hu in
lemma divider_trace (y : B) :
    ∑ i ∈ range p, b.gen ^ i * ι (trace A B (b.gen ^ (p - 1 - i) * (b.gen * y))) =
      (p : B) * ι u * y := by
  rw [← b.basis.sum_repr y]
  simp only [mul_sum, map_sum, b.basis_eq_pow]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ divider_trace_monomial b hd hu _ (by rw [← hd]; exact i.isLt)

end ScottishTwenty.Kummer
end
