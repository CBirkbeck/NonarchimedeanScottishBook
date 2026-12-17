module
public import LocalPerfectoid.Questions.Q33.Laurent
public import LocalPerfectoid.Questions.Q20.BoundaryProduct

/-! # The auxiliary Laurent parameter and arbitrary real powers

The Laurent construction of Problem 32 uses positive exponential weights,
so the variable with weight exp(-r) has index -r there.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Laurent
open ScottishThirtyTwo.Laurent UniformSpace TauCeti.Huber

variable (A : Type) [NormedCommRing A] [IsUltrametricDist A]

/-- The monomial with exponent r. -/
def T (r : ℝ) : B A := Z A (⟨-r, trivial⟩ : I)

/-- The auxiliary topologically nilpotent unit. -/
def t : B A := T A 1

@[simp] theorem T_zero : T A 0 = 1 := by
  have he : (⟨-(0 : ℝ), trivial⟩ : I) = 0 := Subtype.ext (neg_zero)
  rw [T, he]
  exact Completion.coe_one (D A)

theorem T_mul (r s : ℝ) : T A r * T A s = T A (r + s) := by
  have he : (⟨-r, trivial⟩ : I) + ⟨-s, trivial⟩ = ⟨-(r + s), trivial⟩ :=
    Subtype.ext (neg_add r s).symm
  unfold T Z
  rw [term_mul, he, mul_one]

theorem T_pow (r : ℝ) (n : ℕ) : T A r ^ n = T A (n * r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, T_mul, Nat.cast_succ, add_mul, one_mul]

def unit (r : ℝ) : (B A)ˣ :=
  ⟨T A r, T A (-r), by rw [T_mul, add_neg_cancel, T_zero], by rw [T_mul, neg_add_cancel, T_zero]⟩

variable [NormOneClass A]

theorem norm_T (r : ℝ) : ‖T A r‖ = Real.exp (-r) := by
  rw [T, Z, norm_term, norm_one, one_mul]

theorem norm_T_mul (r : ℝ) (x : B A) : ‖T A r * x‖ = Real.exp (-r) * ‖x‖ := by
  refine le_antisymm ((norm_mul_le _ _).trans_eq (by rw [norm_T])) ?_
  have h := norm_mul_le (T A (-r)) (T A r * x)
  rw [← mul_assoc, T_mul, neg_add_cancel, T_zero, one_mul, norm_T, neg_neg] at h
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h

def scale (r : ℝ) : ScottishTwenty.Shell.Scale (B A) (Real.exp (-r)) where
  u := unit A r
  small := (norm_T A r).le
  large := (norm_T A (-r)).trans_le (by rw [Real.exp_neg (-r)])

theorem pseudo_t : IsPseudoUniformizer (t A) :=
  .of_norm_lt_one (unit A 1).isUnit ((norm_T A 1).trans_lt
    (Real.exp_lt_one_iff.mpr (by norm_num)))

instance tate : IsTateRing (B A) :=
  (scale A 1).tate (Real.exp_lt_one_iff.mpr (by norm_num))

end ScottishThirtyThree.Laurent
end
