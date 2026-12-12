module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# A uniform obstruction to approximating the parameter by p-th powers

Over a closed algebraically closed subfield H separated from t, adjoining arbitrarily
high prime-to-p roots of t still leaves all p-th powers a fixed distance from t.
The proof uses a logarithmic derivative estimate before any completion.
-/

open Polynomial

namespace ScottishBookTame

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem derivative_le_of_separated (H : Subfield K) [IsAlgClosed H]
    (z : K) {d : ℝ} (hd : 0 ≤ d) (hsep : ∀ a ∈ H, d ≤ ‖z - a‖) (P : H[X]) :
    d * ‖P.derivative.eval₂ H.subtype z‖ ≤ ‖P.eval₂ H.subtype z‖ := by
  have h := IsAlgClosed.splits P
  induction h using Submonoid.closure_induction with
  | mem P hP =>
    rcases hP with (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · simp
    · simpa using hsep (-a) (H.neg_mem a.property)
  | one => simp
  | mul P Q _ _ ihP ihQ =>
    rw [derivative_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) hd)
    rw [norm_mul, norm_mul, mul_max_of_nonneg _ _ hd]
    apply max_le
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ihP (norm_nonneg _)
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ihQ (norm_nonneg _)

private theorem norm_pow_sub_pow_bound (z a : K) (hz : ‖z‖ ≤ 1) (ha : ‖a‖ ≤ 1)
    (e : ℕ) : ‖z ^ e - a ^ e‖ ≤ ‖z - a‖ := by
  induction e with
  | zero => simp
  | succ e ih =>
    have he : z ^ (e+1) - a ^ (e+1) = z^e * (z-a) + (z^e - a^e) * a := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul, sub_add_sub_cancel]
    rw [he]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le ?_ ?_
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans ih

private theorem sep_root (H : Subfield K) (t : K) (ht' : ‖t‖ < 1)
    (d : ℝ) (hsep : ∀ a ∈ H, d ≤ ‖t - a‖) (z : K) (e : ℕ) (hz : z^e = t)
    (hzn : ‖z‖ ≤ 1) : ∀ a ∈ H, d ≤ ‖z - a‖ := by
  intro a ha
  by_cases han : ‖a‖ ≤ 1
  · have h := hsep (a^e) (H.pow_mem ha _)
    rw [← hz] at h
    exact h.trans (norm_pow_sub_pow_bound z a hzn han e)
  · have hd1 : d ≤ 1 := (by simpa using hsep 0 H.zero_mem : d ≤ ‖t‖).trans ht'.le
    by_contra! h
    apply han
    calc
      ‖a‖ = ‖(a-z) + z‖ := by rw [sub_add_cancel]
      _ ≤ max ‖a-z‖ ‖z‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (by rw [norm_sub_rev]; exact h.le.trans hd1) hzn

theorem norm_natCast_coprime (K : Type*) [NormedField K] [IsUltrametricDist K]
    (p : ℕ) [CharP K p] {e : ℕ} (he : Nat.Coprime e p) : ‖(e : K)‖ = 1 := by
  have hbez := congrArg (fun x : ℤ ↦ (x : K)) (Nat.gcd_eq_gcd_ab e p)
  simp only [he.gcd_eq_one, Int.cast_natCast, Nat.cast_one, Int.cast_add, Int.cast_mul,
    CharP.cast_eq_zero K p, zero_mul, add_zero] at hbez
  apply le_antisymm (IsUltrametricDist.norm_natCast_le_one K _)
  calc
    (1 : ℝ) = ‖(e : K) * (Nat.gcdA e p : K)‖ := by rw [← hbez]; simp
    _ ≤ ‖(e : K)‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)

/-- Adjoining a prime-to-p root of t to H gives no arbitrarily good p-th power
approximations to t. The lower bound is independent of the order of the root. -/
theorem tame_obstruction (p : ℕ) [Fact p.Prime] [CharP K p] (H : Subfield K) [IsAlgClosed H]
    (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ a ∈ H, d ≤ ‖t - a‖) (z : K) (e : ℕ) (he : Nat.Coprime e p)
    (hz : z^e = t) (P Q : H[X]) :
    d * ‖t‖ ≤ ‖t - (P.eval₂ H.subtype z / Q.eval₂ H.subtype z)^p‖ := by
  have hzn : ‖z‖ ≤ 1 := by
    by_contra! h
    have h' := one_le_pow₀ h.le (n := e)
    rw [← norm_pow, hz] at h'
    exact not_lt_of_ge h' ht'
  by_cases hQ : Q.eval₂ H.subtype z = 0
  · have hd1 : d ≤ 1 := (by simpa using hsep 0 H.zero_mem : d ≤ ‖t‖).trans ht'.le
    rw [hQ, div_zero, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
    exact mul_le_of_le_one_left ht.le hd1
  have hpH : (p : H) = 0 := H.subtype.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero K p])
  have hsepz := sep_root H t ht' d hsep z e hz hzn
  have h := derivative_le_of_separated H z hd.le hsepz (X ^ e * Q ^ p - P ^ p)
  rw [map_sub, derivative_mul, derivative_X_pow, derivative_pow, derivative_pow,
    hpH, map_zero, zero_mul, zero_mul, mul_zero, add_zero, zero_mul, zero_mul, sub_zero,
    eval₂_mul, eval₂_mul, eval₂_C, map_natCast, eval₂_X_pow, eval₂_pow,
    norm_mul, norm_mul, norm_natCast_coprime K p he, one_mul, eval₂_sub, eval₂_mul,
    eval₂_X_pow, hz, eval₂_pow, eval₂_pow] at h
  have hle : ‖t‖ ≤ ‖z ^ (e - 1)‖ := by
    rw [← hz, norm_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hzn (Nat.sub_le _ _)
  rw [div_pow, sub_div' (pow_ne_zero p hQ), norm_div]
  apply (le_div_iff₀ (norm_pos_iff.mpr (pow_ne_zero p hQ))).mpr
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hd.le).trans h

end ScottishBookTame
