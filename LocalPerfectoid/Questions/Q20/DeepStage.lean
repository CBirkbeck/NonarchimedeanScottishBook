module
public import LocalPerfectoid.Questions.Q20.DeepNear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Trace estimates with adjustable precision -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep
open Finset
open scoped Classical

variable {k : ℕ}

section
variable {R S B : Type*} [CommRing R] [CommRing S] [CommRing B]
    [Algebra S B] {K : Type*} [NormedField K] {p n s : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {δ : Type*} [Fintype δ]

variable {N : ℕ → ℕ} {a : ℕ → PadicAlgCl p → PadicAlgCl p} {ξ : PadicAlgCl p}
    (h : Approximation p k ξ N a)

include h in
theorem Approximation.projected (Z : Roots p (PadicAlgCl p))
    (j n : ℕ) (hn : (n : ℝ) ≤ (degree p k * speed p k - 1) * N j - k * degree p k)
    (u v : B) (hu : IsIntegral S u) (he : u ^ (p ^ (N j)) * v = 1)
    (E : Subfield (PadicAlgCl p)) (i : ℤ_[p] →+* E)
    (hi : ∀ r, E.subtype (i r) = algebraMap ℚ_[p] (PadicAlgCl p) (PadicInt.Coe.ringHom r))
    (ψ : ℤ_[p] →+* S) (φ : E →+* B)
    (hc : ∀ r, φ (i r) = algebraMap S B (ψ r))
    (σ : δ → PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (t : δ → ℕ)
    (C : δ → PadicAlgCl p → E)
    (hC : ∀ l y, E.subtype (C l y) = twist (a j) (σ l).toAlgHom.toRingHom (t l) y)
    (w : δ → B) (hw : ∀ l, IsIntegral S (w l)) (A : PadicAlgCl p → B)
    (hA : ∀ y ∈ H (PadicAlgCl p) p (N j), A y = ∑ l, w l * (φ (C l y) * u ^ (Z.code (N j) y))) :
    IntegralBound S p n (tuples (H (PadicAlgCl p) p (N j))
      (ι := Fin (degree p k)) (Z.weight v) A) := by
  rw [projected_product Z v u he φ C w A hA]
  apply weighted_sum
  · exact fun q _ ↦ (integralClosure S B).prod_mem fun r _ ↦ hw (q r)
  intro q _
  apply IntegralBound.sum
  intro z hz
  apply IntegralBound.mul _ (hu.pow _)
  apply coefficient_bound E i hi ψ φ hc
  rw [over_coe]
  simp only [hC]
  exact (h.product j (fun r ↦ σ (q r)) (fun r ↦ t (q r)) z hz).mono hn

end

variable {B R S : Type*} [CommRing B] [CommRing R] [CommRing S] [Algebra S R]
    [Algebra S B] [Algebra R B] [IsScalarTower S R B]
    {p : ℕ} [hpr : Fact p.Prime] (D : Kummer.Data p S)
    {ξ : PadicAlgCl p} {N : ℕ → ℕ} {a : ℕ → PadicAlgCl p → PadicAlgCl p}
    (h : Approximation p k ξ N a)
    (Z : Roots p (PadicAlgCl p)) (hZ : Z.root k = ξ)

local notation "η" => algebraMap S B
local notation "μ" => algebraMap S R
local notation "ρ" => algebraMap R B

omit [IsScalarTower S R B] [Algebra S R] [Algebra R B] in
theorem Approximation.nonneg (j : ℕ) (y : PadicAlgCl p) (hξ : ξ ∈ Fourier.D (PadicAlgCl p) p k)
    (h : Approximation p k ξ N a) : High p (a j y) 0 := by
  have hg := (h.near j y).mono (show 0 ≤ gain p k by
    rw [gain_eq]; exact (one_div_pos.mpr (pow_pos rp _)).le)
  have hd : High p (delta ξ y) 0 := by
    unfold delta
    by_cases hy : y = ξ
    · rw [hy, ite_eq_left rfl, ite_eq_right (D_ne hξ), sub_zero]
      exact .inr v_one.ge
    rw [ite_eq_right hy, zero_sub]
    split
    · exact (show High p (1 : PadicAlgCl p) 0 from .inr v_one.ge).neg
    exact .inl neg_zero
  simpa using hg.add small hd

include h hZ in
theorem stage (r : ℕ) {δ : Type*} [Fintype δ] (x z : S) (v : R)
    (hξ : ξ ∈ Fourier.D (PadicAlgCl p) p k) (hp : IsUnit (p : R))
    (hv : (1 + μ (x ^ (p ^ k) + p * z)) * v = 1)
    (A : ℕ → PadicAlgCl p → R)
    (hs : ∀ j y, y ∉ H (PadicAlgCl p) p (N j) → A j y = 0)
    (j : ℕ) (hρ : Function.Injective ρ)
    (U : B) (he : U ^ (p ^ (N j)) = 1 + η (x ^ (p ^ k) + p * z))
    (E : Subfield (PadicAlgCl p)) (i : ℤ_[p] →+* E)
    (hi : ∀ r, E.subtype (i r) = algebraMap ℚ_[p] (PadicAlgCl p) (PadicInt.Coe.ringHom r))
    (ψ : ℤ_[p] →+* S) (φ : E →+* B)
    (hc : ∀ r, φ (i r) = η (ψ r)) (hE : ξ ∈ E)
    (σ : δ → PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (t : δ → ℕ)
    (C : ℕ → δ → PadicAlgCl p → E)
    (hC : ∀ m ≤ j, ∀ l y, E.subtype (C m l y) = twist (a m) (σ l).toAlgHom.toRingHom (t l) y)
    (w : δ → B) (hw : ∀ l, IsIntegral S (w l)) (hw' : (∑ l, w l) = η (D.t r))
    (hA : ∀ m ≤ j, ∀ y ∈ H (PadicAlgCl p) p (N j),
      ρ (A m y) = ∑ l, w l * (φ (C m l y) * U ^ (Z.code (N j) y))) :
    (∀ y, IsIntegral S (A j y)) ∧
    (∃ c : R, IsIntegral S c ∧
      (∑ y ∈ H (PadicAlgCl p) p (N j), A j y) - μ (D.t r) * μ x = μ (D.t k) * c) ∧
    (∀ n m l, m ≤ j → l ≤ j → N n ≤ m → N n ≤ l →
      ∀ y, IntegralBound S p n (A m y - A l y)) ∧
    (∀ n : ℕ, (n : ℝ) ≤ (degree p k * speed p k - 1) * N j - k * degree p k →
      IntegralBound S p n (tuples (H (PadicAlgCl p) p (N j))
        (ι := Fin (degree p k)) (Z.weight v) (A j))) := by
  have hu : IsIntegral S U := IsIntegral.of_pow (pow_pos ppos (N j))
    (he.symm ▸ (isIntegral_one.add isIntegral_algebraMap))
  have hb : IsUnit (p : B) := by rw [← map_natCast ρ]; exact hp.map _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ H (PadicAlgCl p) p (N j)
    · apply IsIntegral.tower_bot hρ
      rw [hA _ le_rfl _ hy]
      apply (integralClosure S B).sum_mem
      intro l _
      apply (hw l).mul
      apply IsIntegral.mul _ (hu.pow _)
      obtain ⟨b, hb, he⟩ := coefficient_bound E i hi ψ φ hc (C j l y) 0 (by
        rw [Nat.cast_zero, hC _ le_rfl]
        exact twist_high (h.nonneg _ _ hξ) _ _ hy)
      rwa [he, pow_zero, one_mul]
    rw [hs j y hy]
    exact isIntegral_zero
  · change Multiple S (μ (D.t k)) _
    apply Multiple.reflect hρ (unit_root D hp k)
    have ht : ρ (μ (D.t r) * μ x) = ∑ l, w l * η x := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        ← sum_mul, hw']
    rw [map_sub, map_sum, ht, ← IsScalarTower.algebraMap_apply,
      sum_congr rfl (hA j le_rfl), sum_comm, ← sum_sub_distrib]
    apply Multiple.sum
    intro l _
    rw [← mul_sum, ← mul_sub, mul_comm]
    exact (near_branch D hb E i hi ψ φ hc h Z hZ (D_pos hξ) j x z U hu he hE (σ l)
      (t l) (C j l) (hC j le_rfl l)).mul (hw l)
  · intro n m l hm hl hm' hl' y
    by_cases hy : y ∈ H (PadicAlgCl p) p (N j)
    · apply IntegralBound.reflect hρ hp
      rw [map_sub, hA _ hm _ hy, hA _ hl _ hy, ← sum_sub_distrib]
      apply IntegralBound.sum
      intro r _
      rw [← mul_sub, ← sub_mul, ← map_sub, mul_comm]
      apply IntegralBound.mul _ (hw r)
      apply IntegralBound.mul _ (hu.pow _)
      apply coefficient_bound E i hi ψ φ hc
      rw [map_sub, hC _ hm, hC _ hl, twist, twist, ← mul_sub, ← map_sub]
      exact (twist_high (h.cauchy n m l hm' hl' y) (σ r) (t r) hy).mono
        (by exact le_add_of_nonneg_right zero_le_one)
    rw [hs m y (fun hh ↦ hy (H_mono (h.mono.monotone hm) hh)),
      hs l y (fun hh ↦ hy (H_mono (h.mono.monotone hl) hh)), sub_self]
    exact ⟨0, isIntegral_zero, by rw [mul_zero]⟩
  · intro n hn
    apply IntegralBound.reflect hρ hp
    rw [tuples_map]
    have hu' : U ^ (p ^ (N j)) * ρ v = 1 := by
      simpa only [he, map_mul, map_add, map_one,
        ← IsScalarTower.algebraMap_apply] using congrArg ρ hv
    have hwt (t : Fin (degree p k) → PadicAlgCl p) : ρ (Z.weight v t) = Z.weight (ρ v) t :=
      map_pow _ _ _
    simp only [hwt]
    exact h.projected Z j n hn U (ρ v) hu hu' E i hi ψ φ hc σ t (C j)
      (hC _ le_rfl) w hw _ (hA _ le_rfl)

end ScottishTwenty.Fourier.Deep
end
