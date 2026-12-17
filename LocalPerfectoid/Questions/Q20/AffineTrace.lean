module
public import LocalPerfectoid.Questions.Q20.AffineContract
public import LocalPerfectoid.Questions.Q20.OrbitWeight
import Mathlib.Tactic.Ring

/-! # From the ordinary trace to affine coordinates -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical

open TauCeti TauCeti.Perfectoid Kummer Fourier.Deep

open SwanSeminormal

variable {p : ℕ} [hp : Fact p.Prime] {S : Type} [CommRing S] [IsIntegralPerfectoid p S]
  (D : Data p S)

open Finset
variable {T : Type} [CommRing T] [Algebra S T] (g : T →ₐ[S] T)
    (hg : ∀ x, g^[p] x = x)
    (hf : ∀ x, g x = x → ∃ a : S, x = algebraMap S T a)
    (ζ : S) (hz : ζ ^ p = 1) (hv : Associated ((1 - ζ) ^ (p - 1)) (p : S))

local notation "j" => algebraMap S T

open Orbit

variable (hζ : ∑ i ∈ range p, ζ ^ i = 0)
    {R : Type} [CommRing R] [IsReduced R] (ρ : T →+* R) (h₀ : (p : R) = 0)
    (σ : R →+* R) (hσ : ∀ x, σ (ρ x) = ρ (g x))

omit [IsIntegralPerfectoid p S] in
include hg hf hζ in
/-- A polynomial in the group operator that lifts the additive translation
by the trace. The geometric sum replaces division by ζ−1. -/
lemma affine_trace (x : T) : ∃ y : T, IsAffine g ζ y ∧
    g y = j ζ * y + ∑ i ∈ range p, g^[i] x := by
  let v (i : ℕ) := ∑ k ∈ range (p - i), ζ ^ k
  have h₁ : v 0 = 0 := by simpa [v] using hζ
  have h₂ : v (p - 1) = 1 := by simp [v, show p - (p - 1) = 1 by have := hp.out.pos; omega]
  have h₃ (i : ℕ) (hi : i < p - 1) : v i = ζ * v (i + 1) + 1 := by
    unfold v
    rw [show p - i = p - (i + 1) + 1 by omega, sum_range_succ', mul_sum, pow_zero]
    simp only [pow_succ']
  have hfix : g (∑ i ∈ range p, g^[i] x) = ∑ i ∈ range p, g^[i] x := by
    rw [map_sum]
    have H := sum_range_succ' (fun i ↦ g^[i] x) p
    rw [sum_range_succ, hg] at H
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at H
    exact add_right_cancel H.symm
  obtain ⟨a, ha⟩ := hf _ hfix
  let y := ∑ i ∈ range p, j (v i) * g^[i] x
  have he : g y = j ζ * y + ∑ i ∈ range p, g^[i] x := by
    unfold y
    rw [map_sum, mul_sum, ← sum_add_distrib]
    conv_lhs =>
      rw [← Nat.sub_add_cancel hp.out.pos, sum_range_succ]
    conv_rhs =>
      rw [← Nat.sub_add_cancel hp.out.pos, sum_range_succ']
    have hs : (p - 1).succ = p := Nat.sub_add_cancel hp.out.pos
    rw [h₁, map_zero, zero_mul, mul_zero, zero_add, Function.iterate_zero_apply, h₂, map_one,
      one_mul,
      ← Function.iterate_succ_apply' g, hs, hg]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [map_mul, AlgHom.commutes, h₃ i (mem_range.mp hi), map_add, map_one, map_mul,
      Function.iterate_succ_apply']
    ring
  exact ⟨y, ⟨a, by rw [← ha]; exact he⟩, he⟩

omit [IsIntegralPerfectoid p S] in
include hz h₀ in
lemma root_one : ρ (j ζ) = 1 := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact h.elim _ _
  | inr h =>
    have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h₀
    apply frobenius_inj _ p
    rw [frobenius_def, frobenius_def, ← map_pow, ← map_pow, hz, map_one, map_one, one_pow]

omit [IsIntegralPerfectoid p S] in
include hz h₀ hσ in
lemma affine_fixed (x : T) (hx : IsAffine g ζ x) :
    σ (diff σ (ρ x)) = diff σ (ρ x) := by
  obtain ⟨a, ha⟩ := hx
  have he : diff σ (ρ x) = ρ (j a) := by
    rw [diff, hσ, ha, map_add, map_mul, root_one ζ hz ρ h₀, one_mul, add_sub_cancel_left]
  rw [he, hσ, AlgHom.commutes]

omit [IsIntegralPerfectoid p S] in
include hg hf hζ hz h₀ hσ in
lemma trace_power (x : T) (hx : σ (diff σ (ρ x)) = diff σ (ρ x)) :
    ∃ y : T, IsAffine g ζ y ∧ ρ (g y - y) = ((p - 1).factorial : R) * diff σ (ρ x) ^ (p - 1) := by
  obtain ⟨y, hy, he⟩ := affine_trace g hg hf ζ hζ (x ^ (p - 1))
  have hi (i : ℕ) : ρ (g^[i] (x ^ (p - 1))) = σ^[i] ((ρ x) ^ (p - 1)) := by
    induction i with
    | zero => exact map_pow _ _ _
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' σ, ← hσ, ih]
  refine ⟨y, hy, ?_⟩
  rw [map_sub, he, map_add, map_mul, root_one ζ hz ρ h₀, one_mul, add_sub_cancel_left,
    map_sum, ← top_pow σ _ hx, ← Orbit.trace p h₀]
  exact sum_congr rfl fun i _ ↦ hi i

end ScottishTwenty.Vertical
end
