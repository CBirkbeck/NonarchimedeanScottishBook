module
public import LocalPerfectoid.Questions.Q20.Double
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Diagonal multipliers on the radical of an exponentially decreasing sequence -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary.Double
open Function Topology Filter UniformSpace

variable {A K : Type} [NormedCommRing A] [NormedField K]

private theorem indices (c : ℕ → ℕ) :
    ∃ k : ℕ → ℕ, (∀ n, c n ≤ k n) ∧ StrictMono (fun n ↦ (n + 1) * k n) := by
  let k : ℕ → ℕ := Nat.rec (c 0) (fun n r ↦ c (n + 1) + r + 1)
  refine ⟨k, ?_, strictMono_nat_of_lt_succ fun n ↦ ?_⟩
  · rintro (_ | n)
    · exact le_rfl
    · change c (n + 1) ≤ c (n + 1) + k n + 1
      omega
  · have h : k n < k (n + 1) := by
      change k n < c (n + 1) + k n + 1
      omega
    exact (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos n)).trans_le
      (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem weight_bound (ρ : ℕ → A →+* K) (hρ : ∀ i a, ‖ρ i a‖ ≤ ‖a‖)
    {π : K} (hπ : π ≠ 0) (hr : ‖π‖ < 1) {d : A} (hd : ∀ i, ρ i d = π ^ i)
    (c k : ℕ → ℕ) (hk : ∀ n, c n ≤ k n) (z : A)
    (hz : z ∈ (Ideal.span {d}).radical) :
    BddAbove (Set.range (fun n ↦ ‖(π ^ (c n + k n))⁻¹ * ρ ((n + 1) * k n) z‖)) := by
  obtain ⟨m, hm⟩ := hz
  have hdv : d ∣ z ^ (m + 1) := by
    rw [pow_succ]
    exact dvd_mul_of_dvd_left (Ideal.mem_span_singleton.mp hm) _
  obtain ⟨a, ha⟩ := hdv
  apply Filter.IsBoundedUnder.bddAbove_range
  refine ⟨max 1 ‖a‖, eventually_atTop.2 ⟨2 * (m + 1), ?_⟩⟩
  intro n hn
  let i := (n + 1) * k n
  let b := (π ^ (c n + k n))⁻¹ * ρ i z
  have he : (c n + k n) * (m + 1) ≤ i := by
    calc
      _ ≤ (k n + k n) * (m + 1) := Nat.mul_le_mul_right _ (Nat.add_le_add_right (hk n) _)
      _ = 2 * (m + 1) * k n := by ring
      _ ≤ i := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le he
  have hb : b ^ (m + 1) = π ^ l * ρ i a := by
    have he' : ρ i d = π ^ ((c n + k n) * (m + 1)) * π ^ l := by
      rw [hd, ← pow_add, ← hl]
    dsimp only [b]
    rw [mul_pow, inv_pow, ← pow_mul, ← map_pow, ha, map_mul, he', mul_assoc, inv_mul_cancel_left₀
      (pow_ne_zero _ hπ)]
  change ‖b‖ ≤ max 1 ‖a‖
  rcases le_total ‖b‖ 1 with h | h
  · exact h.trans (le_max_left _ _)
  apply le_max_of_le_right
  refine (le_self_pow₀ h (Nat.succ_ne_zero m)).trans ?_
  rw [← norm_pow, hb, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hr.le)).trans (hρ i a)

variable (ρ : ℕ → A →+* K) (hρ : ∀ i a, ‖ρ i a‖ ≤ ‖a‖)
  (sep : ∀ a b : A, (∀ n, ρ n a = ρ n b) → a = b)
  (full : ∀ (x : ℕ → K) (C : ℝ), (∀ n, ‖x n‖ ≤ C) →
      ∃ a : A, (∀ n, ρ n a = x n) ∧ ‖a‖ ≤ C)

include hρ sep full in
/-- On differences in the radical there is an A-linear multiplier
which can cancel any prescribed scaling on the indicated subsequence. -/
theorem multiplier {π : K} (hπ : π ≠ 0) (hr : ‖π‖ < 1)
    {d : A} (hd : ∀ i, ρ i d = π ^ i) (c : ℕ → ℕ) :
    ∃ (k : ℕ → ℕ) (f : ring A (Ideal.span {d}).radical →ₗ[A] A),
      ∀ n x, ρ ((n + 1) * k n) (f x) =
        (π ^ (c n + k n))⁻¹ * ρ ((n + 1) * k n) (x.val.1 - x.val.2) := by
  obtain ⟨k, hk, hi⟩ := indices c
  let i := fun n ↦ (n + 1) * k n
  let w := extend i (fun n ↦ (π ^ (c n + k n))⁻¹) (fun _ ↦ 0)
  have hw (n) : w (i n) = (π ^ (c n + k n))⁻¹ := hi.injective.extend_apply _ _ _
  let B := ring A (Ideal.span {d}).radical
  have hex (x : B) : ∃ a : A, ∀ j, ρ j a = w j * ρ j (x.val.1 - x.val.2) := by
    obtain ⟨C, hC⟩ := weight_bound ρ hρ hπ hr hd c k hk _
      ((mem A _).mp x.property)
    have h (j) : ‖w j * ρ j (x.val.1 - x.val.2)‖ ≤ max 0 C := by
      by_cases he : ∃ n, i n = j
      · obtain ⟨n, rfl⟩ := he
        rw [hw]
        exact le_max_of_le_right (hC (Set.mem_range_self n))
      · simp [w, extend_apply' _ _ _ he]
    obtain ⟨a, ha, _⟩ := full _ _ h
    exact ⟨a, ha⟩
  choose f hf using hex
  have hadd (x y : B) : f (x + y) = f x + f y := by
    apply sep
    intro j
    rw [map_add, hf, hf, hf]
    change w j * ρ j ((x.val.1 + y.val.1) - (x.val.2 + y.val.2)) = _
    rw [add_sub_add_comm, map_add, mul_add]
  have hsm (r : A) (x : B) : f (r • x) = r * f x := by
    apply sep
    intro j
    rw [map_mul, hf, hf]
    change w j * ρ j (r * x.val.1 - r * x.val.2) = _
    rw [← mul_sub, map_mul, mul_left_comm]
  refine ⟨k, ⟨⟨f, hadd⟩, hsm⟩, fun n x ↦ ?_⟩
  exact (hf x (i n)).trans (by rw [hw])

end ScottishTwenty.Ordinary.Double
end
