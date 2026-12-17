module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Two Laurent charts detect the coefficients of a node

The embeddings of the two branches after inverting x or y admit a joint
linear retraction, even over a nonreduced base and with smoothing parameter
zero. Keep the constant coefficient from the first branch only.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Node
open LaurentPolynomial

variable {R : Type} [CommRing R]

abbrev Poly (R : Type) [CommRing R] := MvPolynomial (Fin 2) R
def equation (t : R) : Poly R := MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t
abbrev Ring (t : R) := Poly R ⧸ Ideal.span {equation t}

variable (t : R)

def mk : Poly R →ₐ[R] Ring t := Ideal.Quotient.mkₐ R _
def x : Ring t := mk t (MvPolynomial.X 0)
def y : Ring t := mk t (MvPolynomial.X 1)

theorem relation : x t * y t = algebraMap R (Ring t) t := by
  change mk t _ * mk t _ = _
  rw [← map_mul, ← (mk t).commutes t, ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (equation t)))

def chart (u v : LaurentPolynomial R) (h : u * v = C t) : Ring t →ₐ[R] LaurentPolynomial R :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![u,v]) (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hh : u * v = algebraMap R (LaurentPolynomial R) t := h
    simp [equation, hh])

theorem chart_x (u v : LaurentPolynomial R) (h : u * v = C t) :
    chart t u v h (x t) = u := by
  change MvPolynomial.aeval ![u,v] (MvPolynomial.X 0) = u
  simp

theorem chart_y (u v : LaurentPolynomial R) (h : u * v = C t) :
    chart t u v h (y t) = v := by
  change MvPolynomial.aeval ![u,v] (MvPolynomial.X 1) = v
  simp

def left := chart t (T 1) (C t * T (-1)) (by
  rw [mul_left_comm, ← T_add, add_neg_cancel, T_zero, mul_one])

def right := chart t (C t * T (-1)) (T 1) (by
  rw [mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one])

def keep (a : Ring t) (k : ℤ) : LaurentPolynomial R →ₗ[R] Ring t :=
  (Finsupp.linearCombination R (fun n : ℤ ↦ if k ≤ n then a ^ n.toNat else 0)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem keep_term (a : Ring t) (k : ℤ) (b : R) (j : ℤ) :
    keep t a k (C b * T j) =
      algebraMap R (Ring t) b * (if k ≤ j then a ^ j.toNat else 0) := by
  rw [← single_eq_C_mul_T]
  change Finsupp.linearCombination R _ (Finsupp.single j b) = _
  rw [Finsupp.linearCombination_single]
  exact Algebra.smul_def b (if k ≤ j then a ^ j.toNat else 0)

def recover : Ring t →ₗ[R] Ring t :=
  (keep t (x t) 0).comp (left t).toLinearMap +
    (keep t (y t) 1).comp (right t).toLinearMap

private theorem left_monomial (m n : ℕ) :
    left t (x t ^ m * y t ^ n) = C (t ^ n) * T ((m : ℤ) - n) := by
  unfold left
  rw [map_mul, map_pow, map_pow, chart_x, chart_y, mul_pow, T_pow, T_pow,
    mul_one, mul_neg_one, mul_left_comm, ← T_add, map_pow, sub_eq_add_neg]

private theorem right_monomial (m n : ℕ) :
    right t (x t ^ m * y t ^ n) = C (t ^ m) * T ((n : ℤ) - m) := by
  unfold right
  rw [map_mul, map_pow, map_pow, chart_x, chart_y, mul_pow, T_pow, T_pow,
    mul_one, mul_neg_one, mul_assoc, ← T_add, map_pow, add_comm, sub_eq_add_neg]

theorem recover_monomial (m n : ℕ) :
    recover t (x t ^ m * y t ^ n) = x t ^ m * y t ^ n := by
  change keep t (x t) 0 (left t _) + keep t (y t) 1 (right t _) = _
  rw [left_monomial, right_monomial, keep_term, keep_term, map_pow, map_pow, ← relation]
  by_cases h : n ≤ m
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), mul_zero, add_zero, mul_pow, mul_right_comm,
      ← pow_add, show n + ((m:ℤ)-n).toNat = m by omega]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), mul_zero, zero_add, mul_pow, mul_assoc,
      ← pow_add, show m + ((n:ℤ)-m).toNat = n by omega]

theorem recover_eq (z : Ring t) : recover t z = z := by
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective z
  change mk t f = z at hf
  subst z
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | monomial d a =>
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, map_mul (mk t), map_mul (mk t), map_pow (mk t), map_pow (mk t)]
    change recover t (mk t (algebraMap R (Poly R) a) * (x t ^ d 0 * y t ^ d 1)) = _
    have h := congrArg (fun z : Ring t ↦ a • z) (recover_monomial t (d 0) (d 1))
    change a • recover t (x t ^ d 0 * y t ^ d 1) = a • (x t ^ d 0 * y t ^ d 1) at h
    rw [← map_smul, Algebra.smul_def a (x t ^ d 0 * y t ^ d 1)] at h
    exact h

theorem dvd_of_branches (v : R) (z : Ring t)
    (hl : algebraMap R (LaurentPolynomial R) v ∣ left t z)
    (hr : algebraMap R (LaurentPolynomial R) v ∣ right t z) :
    algebraMap R (Ring t) v ∣ z := by
  obtain ⟨u,hu⟩ := hl
  obtain ⟨w,hw⟩ := hr
  refine ⟨keep t (x t) 0 u + keep t (y t) 1 w, ?_⟩
  conv_lhs => rw [← recover_eq t z]
  change keep t (x t) 0 (left t z) + keep t (y t) 1 (right t z) = _
  rw [hu,hw,← Algebra.smul_def,← Algebra.smul_def,map_smul,map_smul,← smul_add]
  exact Algebra.smul_def v (keep t (x t) 0 u + keep t (y t) 1 w)

end ScottishForty.Node
end
