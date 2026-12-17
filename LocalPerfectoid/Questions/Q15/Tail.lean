module
public import LocalPerfectoid.Questions.Q15.Digits
import Mathlib.Tactic.Ring

/-! # Testing a Witt ideal quotient one digit at a time -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open WittVector Finset

variable (p : ℕ) [Fact p.Prime] {V : Type} [CommRing V] [IsDomain V] [CharP V p]
    [PerfectRing V p]

local notation "R" => WittVector p V
local notation "τ" => teichmuller p

/-- For a Witt series with digits c, the first implication tests constant
multipliers. The second strips off the first n+1 terms and tests the
next digit whenever all the discarded terms have a common divisor. -/
theorem tail_test (b : V) (hb : b ≠ 0) (c : ℕ → V) :
    ∃ g : R, (∀ v : V, (∀ i, b ∣ c i * v) → τ b ∣ g * τ v) ∧
      ∀ (x : R), τ b ∣ g * x → ∀ (d : V) (n : ℕ), d ∣ b →
        (∀ i ≤ n, d ∣ c i) → d ∣ c (n + 1) * constantCoeff x := by
  let s (n : ℕ) := ∑ i ∈ range n, (p : R) ^ i * τ (c i)
  have hs (n : ℕ) : s (n + 1) = s n + (p : R) ^ n * τ (c n) := sum_range_succ _ n
  obtain ⟨g, hg⟩ := adic_limit (p : R) s (fun n ↦ by
    rw [hs, add_sub_cancel_left]; exact dvd_mul_right _ _)
  refine ⟨g, fun v hv ↦ ?_, fun x hx d n hd hc ↦ ?_⟩
  · apply closed_dvd (p : R) witt_p_ne (regular_p (show constantCoeff (τ b) ≠ 0 from hb))
    intro n
    have hm : τ b ∣ s n * τ v := by
      unfold s
      rw [sum_mul]
      apply Finset.dvd_sum
      intro i _
      rw [mul_assoc, ← map_mul]
      exact dvd_mul_of_dvd_right (map_dvd τ (hv i)) _
    obtain ⟨z, hz⟩ := hm
    refine ⟨z, ?_⟩
    rw [← hz, ← sub_mul]
    exact dvd_mul_of_dvd_left (hg n) _
  have hd' : d ≠ 0 := by rintro rfl; exact hb (zero_dvd_iff.mp hd)
  have hm : τ d ∣ s (n + 1) := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_right (map_dvd τ (hc i (Nat.le_of_lt_succ (mem_range.mp hi)))) _
  have hdiv := dvd_sub ((map_dvd τ hd).trans hx) (dvd_mul_of_dvd_left hm x)
  obtain ⟨z, hz⟩ := hg (n + 1 + 1)
  have he : g - s (n + 1) = (p : R) ^ (n + 1) * (τ (c (n + 1)) + p * z) := by
    rw [sub_eq_iff_eq_add.mp hz, hs (n + 1), pow_succ]
    ring
  rw [← sub_mul, he, mul_assoc] at hdiv
  have hu := (p_regular (show constantCoeff (τ d) ≠ 0 from hd')).pow_right _ _ hdiv
  have hh := map_dvd constantCoeff hu
  rw [map_mul, map_add, map_mul, map_natCast, CharP.cast_eq_zero V p, zero_mul, add_zero] at hh
  exact hh

end ScottishFifteen
end
