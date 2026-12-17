module
public import LocalPerfectoid.Questions.Q20.DeepChain
public import LocalPerfectoid.Questions.Q20.FourierApprox
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convolution decay at degree one more than the root order -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep

open Finset Filter
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

variable {u : ℕ}

def degree (p u : ℕ) := p ^ u + 1

lemma degree_gt : 1 < degree p u := Nat.succ_lt_succ (pow_pos ppos _)

lemma degree_speed (hu : 0 < u) : 0 < degree p u * speed p u - 1 := by
  have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hq : 1 < (p : ℝ) ^ u := one_lt_pow₀ preal hu.ne'
  have hp' := rp (p := p)
  rw [degree, Nat.cast_add, Nat.cast_one, Nat.cast_pow, speed, pow_succ, mul_comm 2 u, pow_mul]
  field_simp
  nlinarith

/-- A fixed integral margin in additive valuation, exact level of
cyclotomic coefficients, and uniform decay for all products of the
same number of independently chosen twists. -/
structure Approximation (p u : ℕ) [Fact p.Prime] (ξ : PadicAlgCl p)
    (N : ℕ → ℕ) (A : ℕ → PadicAlgCl p → PadicAlgCl p) : Prop where
  mono : StrictMono N
  start : u ≤ N 0
  support : ∀ j z, z ∉ H (PadicAlgCl p) p (N j) → A j z = 0
  cyclotomic : ∀ j z, ∀ E : Subfield (PadicAlgCl p),
    (∀ y ∈ H (PadicAlgCl p) p (N j), y ∈ E) → A j z ∈ E
  near : ∀ j z, High p (A j z - delta ξ z) (gain p u)
  cauchy : ∀ i m n, N i ≤ m → N i ≤ n → ∀ z, High p (A m z - A n z) (i + 1)
  fourier : ∀ j m : ℕ, High p (∑ z ∈ H (PadicAlgCl p) p (N j), z ^ m * A j z)
    (speed p u * N j - u)
  product : ∀ (j : ℕ) (σ : Fin (degree p u) → PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (t : Fin (degree p u) → ℕ) (z : PadicAlgCl p), z ∈ H (PadicAlgCl p) p (N j) →
    High p (folded p (N j) (fun i ↦ twist (A j) (σ i).toAlgHom.toRingHom (t i)) z)
      ((degree p u * speed p u - 1) * N j - u * degree p u)

theorem approximation {ξ : PadicAlgCl p} (hξ : ξ ∈ D (PadicAlgCl p) p u) :
    ∃ N A, Approximation p u ξ N A := by
  obtain ⟨N, P, h⟩ := chain small primitive hξ
  refine ⟨N, coeff p N P, h.mono, h.start, fun j z hz ↦ ite_eq_right hz, h.cyclotomic,
    h.near hξ, fun _ _ _ hm hn ↦ h.cauchy small hm hn, h.fourier, ?_⟩
  intro j σ t z hz
  have hσ (i : Fin (degree p u)) (x : PadicAlgCl p) : ‖(σ i).toAlgHom.toRingHom x‖ = ‖x‖ :=
    (spectralNorm_eq_of_equiv (σ i) x).symm
  simpa only [Fintype.card_fin] using h.product small primitive j _ hσ t hz

variable {ξ : PadicAlgCl p} {N : ℕ → ℕ} {A : ℕ → PadicAlgCl p → PadicAlgCl p}

theorem Approximation.decay (hu : 0 < u) (h : Approximation p u ξ N A) (C : ℝ) :
    ∀ᶠ j in atTop, ∀ (σ : Fin (degree p u) → PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (t : Fin (degree p u) → ℕ) (z : PadicAlgCl p), z ∈ H (PadicAlgCl p) p (N j) →
    High p (folded p (N j) (fun i ↦ twist (A j) (σ i).toAlgHom.toRingHom (t i)) z) C := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + u * degree p u) / (degree p u * speed p u - 1))
  rw [div_lt_iff₀ (degree_speed hu), mul_comm (n : ℝ)] at hn
  filter_upwards [eventually_ge_atTop n] with j hj
  intro σ t z hz
  refine (h.product j σ t z hz).mono ?_
  exact le_sub_iff_add_le.mpr (hn.le.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hj.trans (h.mono.id_le _))) (degree_speed hu).le))

theorem Approximation.cauchy_norm (h : Approximation p u ξ N A) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ l ≥ n, ∀ z, ‖A m z - A l z‖ < ε := by
  obtain ⟨i, hi⟩ := exists_nat_gt (Real.logb ‖(p : PadicAlgCl p)‖ ε)
  refine ⟨N i, fun m hm l hl z ↦ ?_⟩
  rcases h.cauchy i m l hm hl z with he | he
  · rwa [he, norm_zero]
  by_contra! hn
  have ht := (Real.strictAntiOn_logb_of_base_lt_one (norm_p_pos (p := p) (K := PadicAlgCl p))
    small).antitoneOn hε (hε.trans_le hn) hn
  unfold v at he
  linarith

end ScottishTwenty.Fourier.Deep
end
