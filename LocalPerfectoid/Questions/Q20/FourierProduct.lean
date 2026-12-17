module
public import LocalPerfectoid.Questions.Q20.FourierChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates for independently twisted convolution products -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier

open Finset Polynomial
open scoped Classical

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] (hp : ‖(p : K)‖ < 1)
  (hζ : ∀ s : ℕ, ∃ ξ : K, IsPrimitiveRoot ξ (p ^ s))
  {x y : K} {b d : ℝ} {r s l q j : ℕ} {S : Finset K}

variable {ι : Type*} [Fintype ι]

/-- Coefficient of a convolution product at z. -/
def folded (p s : ℕ) (A : ι → K → K) (z : K) : K :=
  ∑ t : ι → ↥(H K p s), if ∏ i, (t i : K) = z then ∏ i, A i (t i) else 0

omit [IsUltrametricDist K] [CharZero K] in
lemma orthogonal (hx : x ∈ H K p s) (hy : y ∈ H K p s) :
    ∑ m ∈ range (p ^ s), (x / y) ^ m = if x = y then (p : K) ^ s else 0 := by
  split
  next he => simp [he, div_self (H_ne hy)]
  next he =>
    apply mul_right_cancel₀ (sub_ne_zero.mpr ((div_eq_one_iff_eq (H_ne hy)).not.mpr he))
    rw [geom_sum_mul, div_pow, mem_H.mp hx, mem_H.mp hy, div_one, sub_self, zero_mul]

omit [IsUltrametricDist K] [CharZero K] in
lemma inversion (A : ι → K → K) (hx : x ∈ H K p s) :
    (p : K) ^ s * folded p s A x =
    ∑ m ∈ range (p ^ s), (x⁻¹) ^ m * ∏ i, ∑ z ∈ H K p s, z ^ m * A i z := by
  have ht (m : ℕ) (i : ι) : (∑ z ∈ H K p s, z ^ m * A i z) =
      ∑ z : ↥(H K p s), (z : K) ^ m * A i z := (sum_attach _ (fun z : K ↦ z ^ m * A i z)).symm
  simp_rw [ht, Fintype.prod_sum, mul_sum]
  rw [sum_comm, folded, mul_sum]
  apply sum_congr rfl
  intro t _
  let y := ∏ i, (t i : K)
  have hy : y ∈ H K p s := by
    rw [mem_H, show y = _ from rfl, ← prod_pow]
    exact prod_eq_one fun i _ ↦ mem_H.mp (t i).property
  rw [sum_congr rfl (g := fun m ↦ (y / x) ^ m * ∏ i, A i (t i)) (fun m _ ↦ ?_),
      ← sum_mul, orthogonal hy hx]
  · change _ * (if y = x then _ else _) = _
    split <;> simp
  · rw [prod_mul_distrib, prod_pow, div_eq_mul_inv, mul_pow]
    unfold y
    ring

omit [Fact p.Prime] [IsUltrametricDist K] [CharZero K] in
lemma High.prod (A : ι → K) (h : ∀ i, High p (A i) b) :
    High p (∏ i, A i) (Fintype.card ι * b) := by
  by_cases he : ∃ i, A i = 0
  · obtain ⟨i, hi⟩ := he
    exact .inl (prod_eq_zero (mem_univ i) hi)
  push Not at he
  right
  rw [v_prod _ _ (fun i _ ↦ he i)]
  have hh := sum_le_sum (s := univ) (f := fun _ ↦ b) (g := fun i ↦ v p (A i))
    (fun i _ ↦ (h i).resolve_left (he i))
  simpa [nsmul_eq_mul] using hh

include hp in
lemma folded_bound (A : ι → K → K) (hx : x ∈ H K p s)
    (h : ∀ (i : ι) (m : ℕ), High p (∑ z ∈ H K p s, z ^ m * A i z) b) :
    High p (folded p s A x) (Fintype.card ι * b - s) := by
  have ht : High p ((p : K) ^ s * folded p s A x) (Fintype.card ι * b) := by
    rw [inversion A hx]
    apply High.sum hp
    intro m _
    have hu : High p ((x⁻¹) ^ m) 0 := .inr (by rw [v_pow, v, norm_inv, H_norm hx, inv_one,
      Real.logb_one, mul_zero])
    exact (hu.mul (High.prod _ (fun i ↦ h i m))).mono (by rw [zero_add])
  by_cases he : folded p s A x = 0
  · exact .inl he
  have hpc : (p : K) ^ s ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ppos.ne')
  have hv := ht.resolve_left (mul_ne_zero hpc he)
  rw [v_mul hpc he, v_pow, v_p hp] at hv
  exact .inr (by linarith)

def twist (A : K → K) (σ : K →+* K) (t : ℕ) (x : K) := x ^ t * σ (A x)

omit [CharZero K] [IsUltrametricDist K] in
include hζ in
lemma twist_bound {A : K → K}
    (h : ∀ m : ℕ, High p (∑ z ∈ H K p s, z ^ m * A z) b)
    (σ : K →+* K) (hσ : ∀ z, ‖σ z‖ = ‖z‖) (t m : ℕ) :
    High p (∑ z ∈ H K p s, z ^ m * twist A σ t z) b := by
  obtain ⟨ξ, hξ⟩ := hζ s
  obtain ⟨u, _, hu⟩ := (hξ.map_of_injective σ.injective).eq_pow_of_pow_eq_one hξ.pow_eq_one
  have hpow (z : K) (hz : z ∈ H K p s) : (σ z) ^ u = z := by
    obtain ⟨i, _, hi⟩ := hξ.eq_pow_of_pow_eq_one (mem_H.mp hz)
    rw [← hi, map_pow, ← pow_mul, mul_comm, pow_mul, hu]
  have he : (∑ z ∈ H K p s, z ^ m * twist A σ t z) =
      σ (∑ z ∈ H K p s, z ^ (u * (m + t)) * A z) := by
    rw [map_sum]
    apply sum_congr rfl
    intro z hz
    rw [map_mul, map_pow, pow_mul, hpow z hz, pow_add, twist, mul_assoc]
  rw [he]
  rcases h (u * (m + t)) with he | he
  · exact .inl (by rw [he, map_zero])
  exact .inr (by rw [v, hσ]; exact he)

include hp hζ in
lemma Chain.product {N : ℕ → ℕ} {P : ℕ → K → K} {ξ : K}
    (h : Chain p ξ N P) (j : ℕ) (σ : ι → K →+* K) (hσ : ∀ i z, ‖σ i z‖ = ‖z‖)
    (t : ι → ℕ) (hx : x ∈ H K p (N j)) :
    High p (folded p (N j) (fun i ↦ twist (coeff p N P j) (σ i) (t i)) x)
      ((Fintype.card ι * speed p - 1) * N j - 2 * Fintype.card ι) := by
  refine (folded_bound hp _ hx (fun i ↦ twist_bound hζ (h.fourier j) (σ i) (hσ i) (t i))).mono ?_
  exact le_of_eq (by ring)

end ScottishTwenty.Fourier
end
