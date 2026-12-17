module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Vanishing of nonconstant powers modulo a monic separable polynomial -/

@[expose] public section
namespace ScottishTwenty.Critical
open Polynomial
variable {R : Type} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

private lemma repeated {P F : R[X]} (hF : F.Monic) (hs : F.Separable)
    (h : F ∣ P) (hd : P.derivative = 0) : F ^ p ∣ P := by
  suffices ∀ k ≤ p, F ^ k ∣ P from this _ le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => exact (pow_one F).symm ▸ h
    | succ n =>
      obtain ⟨L, hL⟩ := ih (by omega)
      have hu : IsUnit (↑(n + 1 : ℕ) : R[X]) := by
        rw [← map_natCast (algebraMap R R[X])]
        apply IsUnit.map
        exact (CharP.isUnit_natCast_iff hp.out).mpr
          (fun hn ↦ (Nat.le_of_dvd (Nat.succ_pos n) hn).not_gt (by omega))
      have hh : (↑(n + 1 : ℕ) : R[X]) * (F.derivative * L) + F * L.derivative = 0 := by
        apply (hF.pow n).mul_right_eq_zero_iff.mp
        rw [hL, derivative_mul, derivative_pow, Nat.add_sub_cancel, pow_succ, map_natCast] at hd
        linear_combination hd
      have hv : F ∣ L := by
        apply (show IsCoprime F F.derivative from hs).dvd_of_dvd_mul_left
        obtain ⟨a, ha⟩ := hu.exists_right_inv
        refine ⟨-(a * L.derivative), ?_⟩
        linear_combination a * hh - F.derivative * L * ha
      rw [hL, pow_succ _ (n + 1)]
      exact mul_dvd_mul (dvd_refl _) hv

lemma coefficient_power {P F : R[X]} (hF : F.Monic) (hs : F.Separable)
    (hdeg : P.natDegree < F.natDegree) {c : R} (h : F ∣ P ^ p - C c) {i : ℕ} (hi : i ≠ 0) :
    P.coeff i ^ p = 0 := by
  have hd : (P ^ p - C c).derivative = 0 := by
    rw [map_sub, derivative_pow, derivative_C, CharP.cast_eq_zero]
    simp
  have he : P ^ p = C c := by
    apply sub_eq_zero.mp
    by_contra hn
    have hl := (hF.pow p).natDegree_le_of_dvd hn (repeated hF hs h hd)
    have hrl : (P ^ p - C c).natDegree < p * F.natDegree := by
      apply (natDegree_sub_le _ _).trans_lt
      rw [natDegree_C]
      exact max_lt (natDegree_pow_le.trans_lt (Nat.mul_lt_mul_of_pos_left hdeg hp.out.pos))
        (Nat.mul_pos hp.out.pos ((Nat.zero_le _).trans_lt hdeg))
    rw [hF.natDegree_pow] at hl
    exact hrl.not_ge hl
  rw [← map_frobenius_expand p] at he
  have h' := congrArg (fun f : R[X] ↦ f.coeff (i * p)) he
  simpa only [coeff_map, coeff_expand_mul hp.out.pos, frobenius_def,
    coeff_C_of_ne_zero (mul_ne_zero hi hp.out.ne_zero)] using h'

end ScottishTwenty.Critical
end
