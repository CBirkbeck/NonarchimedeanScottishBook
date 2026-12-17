module
public import LocalPerfectoid.Questions.Q33.Variable
public import LocalPerfectoid.Questions.Q33.Approx

/-! # Perfectoidness of the auxiliary Tate ring -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Laurent
open TauCeti.Huber TauCeti.Perfectoid

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [NormOneClass A]
    (p : ℕ) [hp : Fact p.Prime] (h : ∀ a : A, ‖a ^ p‖ = ‖a‖ ^ p)
    (hpA : ‖(p : A)‖ ≤ Real.exp (-1))
    (hr : ∀ a : A, ∃ b : A, ‖a - b ^ p‖ ≤ Real.exp (-1) * ‖a‖)

include h hpA in
theorem pb_iff (x : B A) : IsPowerBounded x ↔ ‖x‖ ≤ 1 :=
  (pseudo_t A).isPowerBounded_iff_norm_le_one (powMul p h (hpA.trans_lt small))

include h hpA hr in
/-- Taking the Laurent parameter of exponent 1/p gives the scale at which
the coefficientwise approximation proves the perfectoid criterion. -/
theorem perfectoid : IsPerfectoidTateRing p (B A) := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have he : Real.exp (-(1 / (p : ℝ))) ^ p = Real.exp (-1) := by
    rw [← Real.exp_natCast_mul, mul_neg, mul_one_div_cancel hp'.ne']
  apply (scale A (1 / p)).perfectoid (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hp')))
    (powMul p h (hpA.trans_lt small))
  · rw [norm_nat_B, he]
    exact hpA
  · rw [he]
    exact root_B p h hpA hr

end ScottishThirtyThree.Laurent
end
