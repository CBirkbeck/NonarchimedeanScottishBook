module
public import LocalPerfectoid.Questions.Q20.FourierProduct
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Fourier approximation over the algebraic closure of ℚ_p -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier

open Finset Filter
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma primitive (s : ℕ) : ∃ ξ : PadicAlgCl p, IsPrimitiveRoot ξ (p ^ s) :=
  IsCyclotomicExtension.exists_isPrimitiveRoot (S := {p ^ s}) (PadicAlgCl p) _ rfl
    (pow_pos ppos _).ne'

lemma small : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))]
  exact (PadicAlgCl.norm_extends p p).trans_lt Padic.norm_p_lt_one

lemma primitive_one (p : ℕ) [Fact p.Prime] : ∃ ξ, ξ ∈ D (PadicAlgCl p) p 1 := by
  obtain ⟨ξ, hξ⟩ := primitive (p := p) 1
  refine ⟨ξ, mem_sdiff.mpr ⟨mem_H.mpr hξ.pow_eq_one, ?_⟩⟩
  rw [mem_H, Nat.sub_self, pow_zero, pow_one]
  exact hξ.ne_one (by rw [pow_one]; exact pgt)

def degree (p : ℕ) := p ^ 3 + 1

lemma degree_gt : 1 < degree p := Nat.succ_lt_succ (pow_pos ppos _)

lemma degree_speed : 0 < degree p * speed p - 1 := by
  have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h : (p : ℝ) ^ 3 * speed p = p - 1 := by
    rw [speed]; have := rp (p := p); field_simp
  rw [degree, Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_mul, h, one_mul]
  linarith [speed_pos (p := p)]

/-- A fixed integral margin in additive valuation, exact level of
cyclotomic coefficients, and uniform decay for all products of the
same number of independently chosen twists. -/
structure Approximation (p : ℕ) [Fact p.Prime] (ξ : PadicAlgCl p)
    (N : ℕ → ℕ) (A : ℕ → PadicAlgCl p → PadicAlgCl p) : Prop where
  mono : StrictMono N
  start : 2 ≤ N 0
  support : ∀ j z, z ∉ H (PadicAlgCl p) p (N j) → A j z = 0
  cyclotomic : ∀ j z, ∀ E : Subfield (PadicAlgCl p),
    (∀ y ∈ H (PadicAlgCl p) p (N j), y ∈ E) → A j z ∈ E
  near : ∀ j z, High p (A j z - delta ξ z) (gain p)
  cauchy : ∀ i m n, N i ≤ m → N i ≤ n → ∀ z, High p (A m z - A n z) (i + 1)
  fourier : ∀ j m : ℕ, High p (∑ z ∈ H (PadicAlgCl p) p (N j), z ^ m * A j z)
    (speed p * N j - 2)
  product : ∀ (j : ℕ) (σ : Fin (degree p) → PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (t : Fin (degree p) → ℕ) (z : PadicAlgCl p), z ∈ H (PadicAlgCl p) p (N j) →
    High p (folded p (N j) (fun i ↦ twist (A j) (σ i).toAlgHom.toRingHom (t i)) z)
      ((degree p * speed p - 1) * N j - 2 * degree p)

theorem approximation {ξ : PadicAlgCl p} (hξ : ξ ∈ D (PadicAlgCl p) p 1) :
    ∃ N A, Approximation p ξ N A := by
  obtain ⟨N, P, h⟩ := chain small primitive hξ
  refine ⟨N, coeff p N P, h.mono, h.start, fun j z hz ↦ ite_eq_right hz, h.cyclotomic,
    h.near hξ, fun _ _ _ hm hn ↦ h.cauchy small hm hn, h.fourier, ?_⟩
  intro j σ t z hz
  have hσ (i : Fin (degree p)) (x : PadicAlgCl p) : ‖(σ i).toAlgHom.toRingHom x‖ = ‖x‖ :=
    (spectralNorm_eq_of_equiv (σ i) x).symm
  simpa only [Fintype.card_fin] using h.product small primitive j _ hσ t hz

theorem approximation_exists (p : ℕ) [Fact p.Prime] :
    ∃ ξ ∈ D (PadicAlgCl p) p 1, ∃ N A, Approximation p ξ N A := by
  obtain ⟨ξ, hξ⟩ := primitive_one p
  exact ⟨ξ, hξ, approximation hξ⟩

variable {ξ : PadicAlgCl p} {N : ℕ → ℕ} {A : ℕ → PadicAlgCl p → PadicAlgCl p}

theorem Approximation.decay (h : Approximation p ξ N A) (C : ℝ) :
    ∀ᶠ j in atTop, ∀ (σ : Fin (degree p) → PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (t : Fin (degree p) → ℕ) (z : PadicAlgCl p), z ∈ H (PadicAlgCl p) p (N j) →
    High p (folded p (N j) (fun i ↦ twist (A j) (σ i).toAlgHom.toRingHom (t i)) z) C := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + 2 * degree p) / (degree p * speed p - 1))
  rw [div_lt_iff₀ degree_speed, mul_comm (n : ℝ)] at hn
  filter_upwards [eventually_ge_atTop n] with j hj
  intro σ t z hz
  refine (h.product j σ t z hz).mono ?_
  exact le_sub_iff_add_le.mpr (hn.le.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hj.trans (h.mono.id_le _))) degree_speed.le))

theorem Approximation.cauchy_norm (h : Approximation p ξ N A) {ε : ℝ} (hε : 0 < ε) :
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

end ScottishTwenty.Fourier
end
