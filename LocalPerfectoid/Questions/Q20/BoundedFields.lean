module

public import LocalPerfectoid.Questions.Q20.CommonRoots
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Bounded products cannot supply a ramified Swan algebra

The index set and the algebraic prime ideal in the bounded product are
arbitrary. No continuity, closedness or finiteness is used.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
namespace FieldProduct

variable {ι A : Type} [CommRing A] {E : ι → Type} [∀ i, NormedField (E i)]
    (ρ : ∀ i, A →+* E i) (sep : ∀ x y, (∀ i, ρ i x = ρ i y) → x = y)
    (bdd : ∀ x, ∃ C : ℝ, ∀ i, ‖ρ i x‖ ≤ C)
    (full : ∀ y : (∀ i, E i), ∀ C : ℝ, (∀ i, ‖y i‖ ≤ C) → ∃ x, ∀ i, ρ i x = y i)

include sep full in
private lemma div {x y : A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖ρ i y‖ ≤ C * ‖ρ i x‖) : x ∣ y := by
  have hq (i : ι) : ‖ρ i y / ρ i x‖ ≤ C := by
    rw [norm_div]
    by_cases h0 : ρ i x = 0
    · simpa [h0] using hC
    exact (div_le_iff₀ (norm_pos_iff.mpr h0)).mpr (h i)
  obtain ⟨z, hz⟩ := full _ _ hq
  refine ⟨z, sep _ _ (fun i ↦ ?_)⟩
  rw [map_mul, hz]
  by_cases h0 : ρ i x = 0
  · have hz' : ‖ρ i y‖ ≤ 0 := by simpa [h0] using h i
    simp [h0, norm_le_zero_iff.mp hz']
  exact (mul_div_cancel₀ _ h0).symm

include sep full in
private lemma gcd (q : Ideal A) (a : A) (ha : a ∈ q) (b : A) (hb : b ∈ q) :
    ∃ d ∈ q, d ∣ a ∧ d ∣ b := by
  classical
  obtain ⟨e, he⟩ := full (fun i ↦ if ‖ρ i a‖ ≤ ‖ρ i b‖ then 0 else 1)
    1 (fun i ↦ by split <;> simp)
  let d := e * a + (1 - e) * b
  have hd (i : ι) : ‖ρ i d‖ = max ‖ρ i a‖ ‖ρ i b‖ := by
    unfold d
    rw [map_add, map_mul, map_mul, map_sub, map_one, he]
    split
    · rename_i hi
      simp [max_eq_right hi]
    · rename_i hi
      simp [max_eq_left (le_of_not_ge hi)]
  refine ⟨d, q.add_mem (q.mul_mem_left _ ha) (q.mul_mem_left _ hb),
    div ρ sep full (C := 1) zero_le_one ?_, div ρ sep full (C := 1) zero_le_one ?_⟩
  · intro i
    rw [one_mul, hd]
    exact le_max_left _ _
  · intro i
    rw [one_mul, hd]
    exact le_max_right _ _

private lemma approx {K : Type} [NormedField K] (u : K) (hu : 1 < ‖u‖) (x : K)
    (n : ℕ) (hn : 0 < n) :
    ∃ y : K, ‖y‖ ^ n ≤ ‖x‖ ∧ ‖x‖ ≤ ‖u‖ ^ n * ‖y‖ ^ n := by
  by_cases h0 : x = 0
  · exact ⟨0, by simp [h0, hn.ne']⟩
  obtain ⟨k, hk, hk'⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr h0) (one_lt_pow₀ hu hn.ne')
  refine ⟨u ^ k, ?_, ?_⟩
  · rw [norm_zpow, ← zpow_natCast (n := n), ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast]
    exact hk
  · rw [norm_zpow, ← zpow_natCast (n := n) (a := ‖u‖ ^ k), ← zpow_mul, mul_comm k,
      zpow_mul, zpow_natCast]
    rw [mul_comm, ← zpow_add_one₀ (by positivity)]; exact hk'.le

include sep full bdd in
private lemma divisor {C : ℝ} (u : ∀ i, E i) (hu : ∀ i, 1 < ‖u i‖)
    (hC : ∀ i, ‖u i‖ ≤ C) (q : Ideal A) [hq : q.IsPrime]
    (a : A) (ha : a ∈ q) (n : ℕ) (hn : 0 < n) :
    ∃ d ∈ q, d ^ n ∣ a := by
  choose y hy hy' using fun i ↦ approx (u i) (hu i) (ρ i a) n hn
  obtain ⟨r, hr⟩ := bdd a
  have hyb (i) : ‖y i‖ ≤ max 1 r := by
    by_cases h : ‖y i‖ ≤ 1
    · exact h.trans (le_max_left _ _)
    apply le_max_of_le_right
    exact (le_self_pow₀ (le_of_not_ge h) hn.ne').trans ((hy i).trans (hr i))
  obtain ⟨d, hd⟩ := full _ _ hyb
  have hva : a ∣ d ^ n := div ρ sep full (C := 1) zero_le_one (fun i ↦ by
    rw [one_mul, map_pow, norm_pow, hd]; exact hy i)
  refine ⟨d, hq.mem_of_pow_mem _ (q.mem_of_dvd hva ha),
    div ρ sep full (C := (max 1 C) ^ n) (by positivity) (fun i ↦ ?_)⟩
  rw [map_pow, norm_pow, hd]
  exact (hy' i).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ((hC i).trans (le_max_right _ _)) _) (by positivity))

include sep full bdd in
/-- A Swan algebra over the bounded product has reduced fibres at every
algebraic prime, including primes which are not closed. -/
theorem reduced_fiber {B : Type} [CommRing B] [Algebra A B] (hs : SwanSeminormal B)
    {C : ℝ} (u : ∀ i, E i) (hu : ∀ i, 1 < ‖u i‖)
    (hC : ∀ i, ‖u i‖ ≤ C) (q : Ideal A) [q.IsPrime] :
    IsReduced (q.Fiber B) :=
  reduced_of_divisors hs q (gcd ρ sep full q) (divisor ρ sep bdd full u hu hC q)

end FieldProduct
end ScottishTwenty.Ordinary
end
