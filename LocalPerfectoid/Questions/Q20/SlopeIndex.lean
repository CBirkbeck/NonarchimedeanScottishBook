module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Separating two families of weighted terms

Scales C D^i with D at least eight ensure that a largest term in one
of two sums strictly dominates all other terms of the same parity.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell

variable {C D : ℝ} (hC : 0 < C) (hD : 8 ≤ D)
include hC hD

private theorem slope_index (t : ℝ) (ht : 0 ≤ t) :
    ∃ m : ℕ, t ≤ C * D ^ m ∧
      m + t / (C * D ^ m) ≤ 1 + t / C ∧
      ∀ i : ℕ, i ≠ m → i%2 = m%2 →
        m + t / (C * D ^ m) < i + t / (2 * (C * D ^ i)) := by
  have hD' : 1 < D := by linarith
  have hd : 0 < D := by linarith
  have hex : ∃ m : ℕ, t ≤ C * D ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (t / C) hD'
    exact ⟨m, by rw [mul_comm]; exact ((div_lt_iff₀ hC).mp hm).le⟩
  let m := Nat.find hex
  have hm : t ≤ C * D ^ m := Nat.find_spec hex
  have hut : t / (C * D ^ m) ≤ 1 := (div_le_one (by positivity)).mpr hm
  have hlt (j : ℕ) (hj : j < m) : C * D ^ j < t :=
    lt_of_not_ge (Nat.find_min hex hj)
  refine ⟨m, hm, ?_, fun i hi hpar ↦ ?_⟩
  · suffices (m : ℝ) ≤ t / C by linarith
    by_cases h : m = 0
    · rw [h, Nat.cast_zero]
      positivity
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h
    have h1 := hlt j (by omega)
    have h2 : (m : ℝ) ≤ D ^ j := by
      have hh : j + 1 ≤ 8 ^ j := Nat.lt_pow_self (by decide)
      rw [hj]
      exact (show ((j + 1 : ℕ) : ℝ) ≤ 8 ^ j by exact_mod_cast hh).trans
        (pow_le_pow_left₀ (by norm_num) hD _)
    exact h2.trans ((le_div_iff₀ hC).mpr (by rw [mul_comm]; exact h1.le))
  rcases show m + 2 ≤ i ∨ i + 2 ≤ m by omega with hm'|hi'
  · have h1 : (m : ℝ) + 2 ≤ i := by exact_mod_cast hm'
    have h2 : 0 ≤ t / (2 * (C * D ^ i)) := by positivity
    linarith
  obtain ⟨j, hj⟩ : ∃ j, m = i + (j + 1) + 1 := ⟨m - i - 2, by omega⟩
  have h1 := hlt (i + (j + 1)) (by omega)
  rw [pow_add, show C * (D ^ i * D ^ (j + 1)) = D ^ (j + 1) * (C * D ^ i) by ring] at h1
  have h2 : D ^ (j + 1) / 2 < t / (2 * (C * D ^ i)) := by
    rw [lt_div_iff₀ (by positivity)]
    convert h1 using 1
    ring
  have h3 : (j : ℝ) + 3 ≤ D ^ (j + 1) / 2 := by
    rw [pow_succ, le_div_iff₀ (by norm_num)]
    have hh : j + 1 ≤ 8 ^ j := Nat.lt_pow_self (by decide)
    have h4 : (j : ℝ) + 1 ≤ D ^ j :=
      (show (j : ℝ) + 1 ≤ 8 ^ j by exact_mod_cast hh).trans
        (pow_le_pow_left₀ (by norm_num) hD _)
    nlinarith
  have hj' : (m : ℝ) = i + (j + 1) + 1 := by exact_mod_cast hj
  linarith

theorem slope_dominant {r X : ℝ} (hr : 0 < r) (hr' : r < 1) (hX : 0 < X) (hX' : X ≤ 1)
    (f : ℕ → ℝ)
    (hu : ∀ i : ℕ, f i ≤ r ^ i * X ^ (C⁻¹ + (2 * (C * D ^ i))⁻¹))
    (he : ∀ i : ℕ, r ^ (C * D ^ i) ≤ X → f i = r ^ i * X ^ (C⁻¹ + (C * D ^ i)⁻¹)) :
    ∃ m : ℕ, r * X ^ (2 / C) ≤ f m ∧ ∀ i : ℕ, i ≠ m → i%2 = m%2 → f i < f m := by
  let t := Real.logb r X
  have ht : 0 ≤ t := Real.logb_nonneg_of_base_lt_one hr hr' hX hX'
  have heq : r ^ t = X := Real.rpow_logb hr hr'.ne hX
  obtain ⟨m, h1, h2, h3⟩ := slope_index hC hD t ht
  have hm := he m ((Real.rpow_le_rpow_of_exponent_ge hr hr'.le h1).trans_eq heq)
  have eq (i : ℕ) (b : ℝ) :
      r ^ i * X ^ b = r ^ ((i : ℝ) + t * b) := by
    rw [Real.rpow_add hr, Real.rpow_natCast, Real.rpow_mul hr.le, heq]
  refine ⟨m, ?_, fun i hi hpar ↦ ?_⟩
  · rw [hm, eq, ← heq, ← Real.rpow_mul hr.le]
    conv_lhs => lhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr'.le
    simp only [div_eq_mul_inv] at h2 ⊢
    linarith
  · apply (hu i).trans_lt
    rw [hm, eq, eq]
    apply Real.rpow_lt_rpow_of_exponent_gt hr hr'
    have ht' := h3 i hi hpar
    simp only [div_eq_mul_inv] at ht' ⊢
    linarith

end ScottishTwenty.Shell
end
