module
public import LocalPerfectoid.Questions.Q15.Tail
public import LocalPerfectoid.Questions.Q15.Colon

/-! # Witt noncoherence over a valuation domain of higher rank

For a nonzero b divisible by every power of a nonunit y, use Witt
digits b/y^(n(n+1)/2). The gap between two consecutive exponents
detects divisibility by any desired power of y. This higher-rank
argument requires no Newton polygon.
-/

@[expose] public section
namespace ScottishFifteen
open WittVector Finset

variable (p : ℕ) [Fact p.Prime] {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CharP V p] [PerfectRing V p]

/-- The non-Archimedean ordered value group case of Problem 15. -/
theorem higher (h : ∃ b y : V, b ≠ 0 ∧ y ≠ 0 ∧ ¬IsUnit y ∧ ∀ n : ℕ, y ^ n ∣ b) :
    ¬TauCeti.IsCoherentRing (WittVector p V) := by
  intro hcoh
  obtain ⟨b, y, hb, hy, hnu, hyb⟩ := h
  let s (n : ℕ) := ∑ i ∈ range n, (i + 1)
  choose c hc using fun n ↦ hyb (s n)
  have hne (n : ℕ) : c n ≠ 0 := fun hn ↦ hb (by rw [hc n, hn, mul_zero])
  have hs (n : ℕ) : c n = y ^ (n + 1) * c (n + 1) := by
    apply mul_left_cancel₀ (pow_ne_zero (s n) hy)
    rw [← hc n, ← mul_assoc, ← pow_add, hc (n + 1)]
    rw [show s (n + 1) = s n + (n + 1) from sum_range_succ _ _]
  have hd (n i : ℕ) (hi : i ≤ n) : c n ∣ c i := by
    induction n, hi using Nat.le_induction with
    | base => exact dvd_rfl
    | succ n _ ih =>
      have hh : c (n + 1) ∣ c n := by rw [hs n]; exact dvd_mul_left _ _
      exact hh.trans ih
  obtain ⟨g, hl, hr⟩ := tail_test p b hb c
  obtain ⟨Q, hQ⟩ := principal_colon
    (f := teichmuller p b) (show constantCoeff _ ≠ 0 from hb) g
  let q := constantCoeff Q
  have hmin (v : V) (hv : ∀ n : ℕ, y ^ n ∣ v) : q ∣ v := by
    have hu (i : ℕ) : b ∣ c i * v := by
      rw [hc i, mul_comm _ (c i)]
      exact mul_dvd_mul_left _ (hv (s i))
    exact map_dvd constantCoeff ((hQ _).mp (hl v hu))
  have hq (n : ℕ) : y ^ (n + 1) ∣ q := by
    have hh := hr Q ((hQ _).mpr dvd_rfl) (c n) n ⟨y ^ (s n), by rw [hc n, mul_comm]⟩ (hd n)
    rw [hs n, mul_comm _ (c (n + 1)), mul_dvd_mul_iff_left (hne _)] at hh
    exact hh
  obtain ⟨v, hv⟩ : y ∣ q := by simpa using hq 0
  have hdv (n : ℕ) : y ^ n ∣ v := by
    have hh := hq n
    rwa [hv, pow_succ', mul_dvd_mul_iff_left hy] at hh
  have hv' : v ≠ 0 := by
    intro he
    have hh := hmin b hyb
    rw [hv, he, mul_zero] at hh
    exact hb (zero_dvd_iff.mp hh)
  obtain ⟨z, hz⟩ := hmin v hdv
  rw [hv, mul_comm y v, mul_assoc] at hz
  have hu : y * z = 1 := (mul_left_cancel₀ hv' ((mul_one v).trans hz)).symm
  exact hnu (isUnit_of_mul_isUnit_left (show IsUnit (y * z) by rw [hu]; exact isUnit_one))

end ScottishFifteen
end
