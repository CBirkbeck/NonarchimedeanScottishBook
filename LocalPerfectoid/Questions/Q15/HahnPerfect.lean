module

public import LocalPerfectoid.Questions.Q15.HahnBall
public import LocalPerfectoid.Questions.Q15.HahnApprox
public import Mathlib.Algebra.Field.ZMod

/-! # Spherically complete perfect fields with full real value group -/

@[expose] public section
noncomputable section
namespace ScottishFifteen

open HahnSeries TauCeti
open scoped Hahn

set_option maxHeartbeats 1300000

variable (p : ℕ) [hp : Fact p.Prime]

namespace Hahn
variable (k : Type) [Field k] [CharP k p]

theorem characteristic : CharP (HahnSeries ℝ k) p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  rw [← map_natCast (C : k →+* HahnSeries ℝ k),CharP.cast_eq_zero k p,map_zero]

omit [CharP k p] in
/-- To improve an approximate root, it suffices to cancel the leading term.
Its exponent can be divided by p and its coefficient has a pth root. -/
theorem approximate [PerfectRing k p] (x : HahnSeries ℝ k) (hx : x ≠ 0) :
    ∃ t : HahnSeries ℝ k, ‖x - t^p‖ < ‖x‖ := by
  obtain ⟨a,ha⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p)).2 x.leadingCoeff
  change a ^ p = x.leadingCoeff at ha
  have hpn : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨single (x.order / p) a,?_⟩
  rw [single_pow,nsmul_eq_mul,mul_div_cancel₀ _ hpn,ha]
  let z := x - single x.order x.leadingCoeff
  by_cases hz : z = 0
  · exact (show ‖z‖ < ‖x‖ from by rw [hz,norm_zero]; exact norm_pos_iff.mpr hx)
  have hlt := order_lt_order_of_eq_add_single (x := x)
    (show x = z + single x.order x.leadingCoeff from (sub_add_cancel _ _).symm) hz
  change size z < size x
  rw [size_ne hz,size_ne hx,Real.exp_lt_exp,neg_lt_neg_iff]
  exact hlt

theorem perfect [PerfectRing k p] : PerfectRing (HahnSeries ℝ k) p := by
  have := characteristic p k
  exact perfect_of_approx p _ (approximate p k)

end Hahn

/-- A concrete positive example for each prime, the real-exponent Hahn
series field over the prime field. -/
theorem positive_field :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CharP K p) (_ : PerfectRing K p) (_ : SphericallyCompleteSpace K),
      ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r :=
  ⟨HahnSeries ℝ (ZMod p),inferInstance,inferInstance,Hahn.characteristic p (ZMod p),
    Hahn.perfect p (ZMod p),inferInstance,Hahn.all_sizes (ZMod p)⟩

end ScottishFifteen
end
