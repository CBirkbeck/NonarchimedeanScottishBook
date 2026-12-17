module

public import LocalPerfectoid.Questions.Q20.WeightedDigits
import Mathlib.Algebra.CharP.Lemmas

/-! # Finite weighted roots with simultaneous seminorm estimates

The same ring element works for every nonarchimedean multiplicative
seminorm bounded by one. Mixed terms are bounded by the value of p
times the maximum of the pure terms.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep
open TauCeti.Perfectoid Kummer Finset

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S]

section Estimates

variable (v : MulRingSeminorm S) (hv : IsNonarchimedean v) (hb : ∀ a, v a ≤ 1)
include hv hb

private lemma mixed_le (k : ℕ) {a b : S} {c : ℝ} (ha : v a ^ (p ^ k) ≤ c)
    (hb' : v b ^ (p ^ k) ≤ c) :
    v ((a + b) ^ (p ^ k) - (a ^ (p ^ k) + b ^ (p ^ k))) ≤ v (p : S) * c := by
  rw [Commute.add_pow_prime_pow_eq' hp.out (Commute.all a b), add_sub_cancel_left, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
  rcases (Ioo 0 (p ^ k)).eq_empty_or_nonempty with h | h
  · rw [h, sum_empty, map_zero]
    exact (pow_nonneg (apply_nonneg _ _) _).trans ha
  obtain ⟨i, hi, he⟩ := hv.finset_image_add_of_nonempty
    (fun i ↦ a ^ i * b ^ (p ^ k - i) * ↑((p ^ k).choose i / p)) h
  apply he.trans
  rw [map_mul]
  apply (mul_le_of_le_one_right (apply_nonneg _ _) (hb _)).trans
  rw [map_mul, map_pow, map_pow]
  let t := max (v a) (v b)
  have ht : 0 ≤ t := (apply_nonneg v a).trans (le_max_left _ _)
  calc
    _ ≤ t ^ i * t ^ (p ^ k - i) := mul_le_mul
      (pow_le_pow_left₀ (apply_nonneg v a) (le_max_left _ _) _)
      (pow_le_pow_left₀ (apply_nonneg v b) (le_max_right _ _) _)
      (pow_nonneg (apply_nonneg v b) _) (pow_nonneg ht _)
    _ = t ^ (p ^ k) := by rw [← pow_add, Nat.add_sub_of_le (mem_Ioo.mp hi).2.le]
    _ ≤ c := by rcases le_total (v a) (v b) with h | h <;> simp [t, h, ha, hb']

private theorem approx_sum {X Y : ℕ → S} (k : ℕ)
    (he : ∀ i, X i = Y i ^ (p ^ k) + X (i + 1)) (N : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (hy : ∀ i, i < N → v (Y i) ^ (p ^ k) ≤ c) :
    v (∑ i ∈ range N, Y i) ^ (p ^ k) ≤ c ∧
      v ((∑ i ∈ range N, Y i) ^ (p ^ k) + X N - X 0) ≤ v (p : S) * c := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty, map_zero, zero_pow (pow_ne_zero k hp.out.ne_zero),
      zero_add, sub_self]
    exact ⟨hc, mul_nonneg (apply_nonneg _ _) hc⟩
  | succ N ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (fun i hi ↦ hy i (Nat.lt_succ_of_lt hi))
    have hy' := hy N (Nat.lt_succ_self _)
    rw [sum_range_succ]
    constructor
    · apply (pow_le_pow_left₀ (apply_nonneg _ _) (hv _ _) _).trans
      rcases le_total (v (∑ i ∈ range N, Y i)) (v (Y N)) with h | h
      · rwa [max_eq_right h]
      rwa [max_eq_left h]
    let a := ∑ i ∈ range N, Y i
    have eq : (a + Y N) ^ (p ^ k) + X (N + 1) - X 0 =
        ((a + Y N) ^ (p ^ k) - (a ^ (p ^ k) + Y N ^ (p ^ k))) + (a ^ (p ^ k) + X N - X 0) := by
      rw [he N]
      abel
    rw [eq]
    exact (hv _ _).trans (max_le (mixed_le v hv hb k ih₁ hy') ih₂)

/-- The weighted partial sum and its error at every finite truncation. -/
theorem weighted_estimates {X Y : ℕ → S} (k : ℕ) (π : S)
    (he : ∀ i, X i = Y i ^ (p ^ k) + X (i + 1)) (hd : ∀ i, X i ∣ Y i ^ (p ^ k + 1))
    (hπ : ∀ i, π ^ i ∣ X i) (N : ℕ) :
    v (∑ i ∈ range N, Y i) ^ (p ^ k) ≤ v (X 0) ^ exponent (p ^ k) N ∧
      v ((∑ i ∈ range N, Y i) ^ (p ^ k) - X 0) ≤
        max (v π ^ N) (v (p : S) * v (X 0) ^ exponent (p ^ k) N) := by
  have hQ := pow_pos hp.out.pos k
  let c := v (X 0) ^ exponent (p ^ k) N
  have hc : 0 ≤ c := Real.rpow_nonneg (apply_nonneg _ _) _
  have hy (i : ℕ) (hi : i < N) : v (Y i) ^ (p ^ k) ≤ c :=
    (weighted_bound v hv hb hQ he hd i).2.trans
      (Real.rpow_le_rpow_of_exponent_ge_of_imp (apply_nonneg _ _) (hb _)
        (exponent_mono _ hi) (fun _ h ↦ ((exponent_pos hQ (i + 1)).ne' h).elim))
  obtain ⟨h₁, h₂⟩ := approx_sum v hv hb k he N hc hy
  refine ⟨h₁, ?_⟩
  let a := (∑ i ∈ range N, Y i) ^ (p ^ k)
  rw [show a - X 0 = -X N + (a + X N - X 0) by abel]
  apply (hv _ _).trans
  rw [map_neg_eq_map, ← map_pow]
  exact max_le_max (semile_of_dvd v hb (hπ N)) h₂

end Estimates

/-- A simultaneous approximate root lying in the algebraic radical of x. -/
theorem exists_weighted [IsIntegralPerfectoid p S] (D : Data p S) (x : S) (k N : ℕ)
    (π u : S) (hd : π ∣ D.t 1) (hu : u ^ (p ^ k) = π) :
    ∃ H : S, H ∈ (Ideal.span {x}).radical ∧
      ∀ v : MulRingSeminorm S, IsNonarchimedean v → (∀ a, v a ≤ 1) →
        v H ^ (p ^ k) ≤ v x ^ exponent (p ^ k) N ∧
          (v π ^ N < v x → v (p : S) * v x ^ exponent (p ^ k) N < v x → v H ^ (p ^ k) = v x) := by
  obtain ⟨X, Y, hx, he, hz, hπ⟩ := weighted_digits D x k π u hd hu
  subst x
  refine ⟨_, weighted_mem (pow_pos hp.out.pos k) he hz N, fun v hv hb ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := weighted_estimates v hv hb k π he hz hπ N
  refine ⟨h₁, fun hπ' hp' ↦ ?_⟩
  have e := hv.add_eq_right_of_lt (map_neg_eq_map v) (h₂.trans_lt (max_lt hπ' hp'))
  rwa [sub_add_cancel, map_pow] at e

end ScottishTwenty.Fourier.Deep
end
