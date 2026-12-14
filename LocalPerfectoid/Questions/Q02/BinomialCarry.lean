module

public import Mathlib.Data.Nat.Choose.Lucas

/-!
# Two coefficients in the proposed sheafy counterexample to Question 2

The first identity kills the unwanted constant coefficient in characteristic p.
The same binomial coefficient, at the special index in each finite approximation
to the sharp map, is p times a unit which is 1 modulo p. These are arithmetic
lemmas only. The Banach algebras and the analytic argument are in the proof note.
-/

@[expose] public section
namespace ScottishBook.Question02.BinomialCarry

/-- Constant term in the tilted substitution, before reduction modulo p. -/
theorem constant_term (p j : ℕ) (hp : 0 < p) (hj : 0 < j) :
    (p * j).choose j = p * (p * j - 1).choose (j - 1) := by
  have h := Nat.add_one_mul_choose_eq (p * j - 1) (j - 1)
  rw [Nat.sub_add_cancel (Nat.mul_pos hp hj), Nat.sub_add_cancel hj] at h
  apply Nat.mul_right_cancel hj
  rw [← h, Nat.mul_right_comm p]

theorem constant_term_vanishes (p j : ℕ) (hp : 0 < p) (hj : 0 < j) :
    p ∣ (p * j).choose j :=
  ⟨_, constant_term p j hp hj⟩

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
private theorem digit (n : ℕ) (hp : 0 < p) :
    p ^ (n + 1) - 1 = (p - 1) + p * (p ^ n - 1) := by
  rw [pow_succ', Nat.mul_sub_left_distrib, Nat.mul_one]
  have := Nat.mul_le_mul_left p (show 1 ≤ p ^ n from Nat.pow_pos hp)
  rw [Nat.mul_one] at this
  omega

/-- Lucas' congruence strips a pair of matching digits p - 1 at a time. -/
theorem exceptional_unit (n : ℕ) :
    (p ^ (n + 1) - 1).choose (p ^ n - 1) ≡ 1 [MOD p] := by
  have hp := (Fact.out : p.Prime).pos
  have ht : p - 1 < p := by omega
  induction n with
  | zero => simp [Nat.ModEq.refl]
  | succ n ih =>
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    have hmod (m : ℕ) : (p ^ (m + 1) - 1) % p = p - 1 := by
      rw [digit p m hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    have hdiv (m : ℕ) : (p ^ (m + 1) - 1) / p = p ^ m - 1 := by
      rw [digit p m hp, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ht, Nat.zero_add]
    rw [hmod, hmod, hdiv, hdiv, Nat.choose_self, Nat.one_mul]
    exact ih

/-- The dominant nonconstant term in the untilt survives with valuation exactly one. -/
theorem exceptional_coefficient (n : ℕ) :
    ∃ b : ℕ, (p ^ (n + 1)).choose (p ^ n) = p * b ∧ b ≡ 1 [MOD p] := by
  refine ⟨_, ?_, exceptional_unit p n⟩
  rw [pow_succ']
  exact constant_term p _ (Fact.out : p.Prime).pos (Nat.pow_pos (Fact.out : p.Prime).pos)

end ScottishBook.Question02.BinomialCarry
end
