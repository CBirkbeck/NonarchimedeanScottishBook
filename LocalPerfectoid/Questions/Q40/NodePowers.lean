module

public import LocalPerfectoid.Questions.Q40.Node
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Regular.Basic

/-!
# Splitting relative powers at a node

The relative power map from the node with parameter `t ^ p` to that
with parameter `t` admits an explicit linear left inverse. This works
over any commutative base, including after arbitrary base change.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Node
open LaurentPolynomial

variable {R : Type} [CommRing R] (t : R)

/-- A linear induction principle requiring neither flatness nor a
nonzero smoothing parameter. -/
theorem branch_induction {P : Ring t → Prop} (z : Ring t)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : R) a, P a → P (r • a))
    (hx : ∀ n : ℕ, P (x t ^ n)) (hy : ∀ n : ℕ, P (y t ^ n)) : P z := by
  have h (a : Ring t) (k : ℤ) (ha : ∀ n : ℕ, P (a ^ n))
      (f : LaurentPolynomial R) : P (keep t a k f) := by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact hadd _ _ hf hg
    | C_mul_T j b =>
      rw [keep_term, ← Algebra.smul_def]
      apply hsmul
      split
      · exact ha _
      · simpa using hsmul 0 _ (ha 0)
  rw [← recover_eq t z]
  exact hadd _ _ (h _ 0 hx (left t z)) (h _ 1 hy (right t z))

variable (p : ℕ)

/-- On the special fibre this is the relative Frobenius, with the
Frobenius twist written in its nodal coordinates. -/
def powerMap : Ring (t ^ p) →ₐ[R] Ring t :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![x t ^ p, y t ^ p]) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [equation, ← mul_pow, relation])

theorem powerMap_x : powerMap t p (x (t ^ p)) = x t ^ p := by
  change MvPolynomial.aeval ![x t ^ p, y t ^ p] (MvPolynomial.X 0) = x t ^ p
  simp

theorem powerMap_y : powerMap t p (y (t ^ p)) = y t ^ p := by
  change MvPolynomial.aeval ![x t ^ p, y t ^ p] (MvPolynomial.X 1) = y t ^ p
  simp

def divideExponents (R : Type) [CommRing R] :
    LaurentPolynomial R →ₗ[R] LaurentPolynomial R :=
  (Finsupp.linearCombination R (fun n : ℤ ↦ T (n / p))).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

private theorem divide_term (hp : 0 < p) (b : R) (j : ℤ) :
    divideExponents p R (C b * T (p * j)) = C b * T j := by
  rw [← single_eq_C_mul_T]
  change Finsupp.linearCombination R _ (Finsupp.single (↑p * j) b) = _
  rw [Finsupp.linearCombination_single, Int.mul_ediv_cancel_left _ (by omega),
    smul_eq_C_mul]

def retract : Ring t →ₗ[R] Ring (t ^ p) :=
  (keep (t ^ p) (x (t ^ p)) 0).comp
    ((divideExponents p R).comp (left t).toLinearMap) +
  (keep (t ^ p) (y (t ^ p)) 1).comp
    ((divideExponents p R).comp (right t).toLinearMap)

private theorem divide_pos (hp : 0 < p) (n : ℕ) :
    divideExponents p R ((T 1 ^ p) ^ n) = C 1 * T n := by
  rw [T_pow, T_pow, mul_one, mul_comm (n : ℤ), ← divide_term p hp (1 : R) n,
    map_one, one_mul]

private theorem divide_neg (hp : 0 < p) (n : ℕ) :
    divideExponents p R (((C t * T (-1)) ^ p) ^ n) = C ((t ^ p) ^ n) * T (-n) := by
  rw [mul_pow, mul_pow, T_pow, T_pow, mul_neg_one, mul_neg, mul_comm (n : ℤ),
    ← mul_neg, ← map_pow, ← map_pow, divide_term p hp]

theorem retract_powerMap (hp : 0 < p) (z : Ring (t ^ p)) :
    retract t p (powerMap t p z) = z := by
  induction z using branch_induction with
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]
  | hx n =>
    rw [map_pow, powerMap_x]
    change keep (t ^ p) (x (t ^ p)) 0 (divideExponents p R (left t _)) +
      keep (t ^ p) (y (t ^ p)) 1 (divideExponents p R (right t _)) = _
    rw [map_pow (left t), map_pow (left t), map_pow (right t), map_pow (right t)]
    unfold left right
    rw [chart_x, chart_x,
      divide_pos p hp, divide_neg t p hp, keep_term, keep_term,
      ite_eq_left (by omega), ite_eq_right (by omega), mul_zero, add_zero,
      map_one, one_mul, Int.toNat_natCast]
  | hy n =>
    rw [map_pow, powerMap_y]
    change keep (t ^ p) (x (t ^ p)) 0 (divideExponents p R (left t _)) +
      keep (t ^ p) (y (t ^ p)) 1 (divideExponents p R (right t _)) = _
    rw [map_pow (left t), map_pow (left t), map_pow (right t), map_pow (right t)]
    unfold left right
    rw [chart_y, chart_y,
      divide_neg t p hp, divide_pos p hp, keep_term, keep_term]
    cases n with
    | zero => simp
    | succ n =>
      rw [ite_eq_right (by omega), ite_eq_left (by omega),
        mul_zero, zero_add, map_one, one_mul, Int.toNat_natCast]

theorem powerMap_injective (hp : 0 < p) : Function.Injective (powerMap t p) :=
  Function.LeftInverse.injective (g := retract t p) (retract_powerMap t p hp)

end ScottishForty.Node
end
