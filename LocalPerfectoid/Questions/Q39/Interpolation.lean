module

public import TauCeti.RingTheory.Affinoid.ValueGroup
public import TauCeti.RingTheory.Affinoid.PowerBounded
public import Mathlib.Algebra.Polynomial.Reverse
public import TauCeti.RingTheory.Affinoid.NoetherNormalization
public import TauCeti.RingTheory.Affinoid.MinimalPolynomial
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniqueFactorization
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import LocalPerfectoid.Questions.Q39.Affinoid

/-! # Interpolation for bounded powers via unit tests

Evaluating reversed minimal polynomials at powers of a single
Tate variable will recover bounds on their coefficients.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic
open Polynomial TauCeti

section Algebra
variable {R S : Type} [CommRing R] [CommRing S]

theorem eval_scaled (p : R[X]) (a : R) :
    (p.scaleRoots a).eval 1 = p.reverse.eval a := by
  have h : p.reverse.natDegree < p.natDegree + 1 := by rw [reverse_natDegree]; omega
  rw [eval_eq_sum_range, natDegree_scaleRoots, eval_eq_sum_range' h, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ p.natDegree := by simpa using Finset.mem_range.mp hi
  rw [coeff_scaleRoots, one_pow, mul_one, coeff_reverse, revAt_le hi']
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hi']

variable [IsDomain R] [IsIntegrallyClosed R] [IsDomain S] [Algebra R S]
  [Module.IsTorsionFree R S] [Algebra.IsIntegral R S]

theorem unit_eval (s : S) (h : IsUnit (1 - s)) : IsUnit ((minpoly R s).eval 1) := by
  let := h.invertible
  let b := ⅟(1 - s)
  have : Invertible b := invertibleInvOf
  let p := minpoly R b
  have hd : minpoly R s ∣ p.reverse.comp (1 - X) := by
    apply minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral _)
    rw [aeval_def, eval₂_comp, eval₂_sub, eval₂_one, eval₂_X]
    have he : ⅟b = 1 - s := invOf_invOf _
    rw [← he, eval₂_reverse_eq_zero_iff]
    exact minpoly.aeval R b
  apply isUnit_of_dvd_one
  have hh := eval_dvd (x := 1) hd
  rw [eval_comp, eval_sub, eval_one, eval_X, sub_self, ← coeff_zero_eq_eval_zero,
    coeff_zero_reverse,
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := R) b)).leadingCoeff] at hh
  exact hh

theorem unit_reverse (s : S) {a : R} (ha : a ≠ 0) (h : IsUnit (1 - a • s)) :
    IsUnit ((minpoly R s).reverse.eval a) := by
  have hu := unit_eval (R := R) _ h
  rw [IsIntegrallyClosed.minpoly_smul ha (Algebra.IsIntegral.isIntegral _), eval_scaled] at hu
  exact hu

end Algebra

section Interpolation
variable {T : Type} [NormedCommRing T] [IsUltrametricDist T] [NormMulClass T]

omit [NormMulClass T] in
private theorem sub_le {x y : T} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

theorem interpolate [Nontrivial T] (n : ℕ) (a : ℕ → T) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hd : ∀ i j, i < j → ‖a j - a i‖ = 1) (p : T[X]) (hp : p.natDegree ≤ n)
    (he : ∀ i, i ≤ n → ‖p.eval (a i)‖ ≤ 1) : ∀ i, ‖p.coeff i‖ ≤ 1 := by
  induction n generalizing a p with
  | zero =>
    have h := he 0 le_rfl
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp), eval_C] at h
    intro i
    by_cases hi : i = 0
    · exact hi.symm ▸ h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact zero_le_one
  | succ n ih =>
    let q := p /ₘ (X - C (a 0))
    have hq : q.natDegree ≤ n := by
      unfold q
      rw [natDegree_divByMonic p (monic_X_sub_C _), natDegree_X_sub_C]
      omega
    have e : C (p.eval (a 0)) + (X - C (a 0)) * q = p := by
      rw [← modByMonic_X_sub_C_eq_C_eval]
      exact modByMonic_add_div _ _
    have hb : ∀ i, ‖q.coeff i‖ ≤ 1 := by
      refine ih (fun i ↦ a (i + 1)) (fun i ↦ ha _) (fun i j h ↦ hd _ _ (by omega)) q hq ?_
      intro i hi
      have hi' := congrArg (eval (a (i + 1))) e
      rw [eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_C, add_comm,
        ← eq_sub_iff_add_eq] at hi'
      have hv := sub_le (he (i + 1) (by omega)) (he 0 (by omega))
      rw [← hi', norm_mul, hd 0 (i + 1) (by omega), one_mul] at hv
      exact hv
    intro i
    rw [← e, sub_mul, coeff_add, coeff_sub, coeff_C_mul]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le
    · rw [coeff_C]; split
      · exact he _ (by omega)
      simp
    apply sub_le
    · cases i with
      | zero => simp
      | succ i => rw [coeff_X_mul]; exact hb _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _)).trans (by rw [one_mul]; exact hb _)

end Interpolation
end ScottishThirtyNine.Charts.Intrinsic
end
