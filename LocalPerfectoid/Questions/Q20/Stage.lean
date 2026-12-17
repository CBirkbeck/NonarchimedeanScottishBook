module
public import LocalPerfectoid.Questions.Q20.Near
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Uniform estimates at one split Kummer stage -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier
open Finset
open scoped Classical

variable {B R S : Type*} [CommRing B] [CommRing R] [CommRing S] [Algebra S R]
    [Algebra S B] [Algebra R B] [IsScalarTower S R B]
    {p : ℕ} [hpr : Fact p.Prime] (D : Kummer.Data p S)
    {ξ : PadicAlgCl p} {N : ℕ → ℕ} {a : ℕ → PadicAlgCl p → PadicAlgCl p}
    (h : Approximation p ξ N a)
    (Z : Roots p (PadicAlgCl p)) (hZ : Z.root 1 = ξ)

local notation "η" => algebraMap S B
local notation "μ" => algebraMap S R
local notation "ρ" => algebraMap R B

omit [IsScalarTower S R B] [Algebra S R] [Algebra R B] in
theorem Approximation.nonneg (j : ℕ) (y : PadicAlgCl p) (hξ : ξ ∈ Fourier.D (PadicAlgCl p) p 1)
    (h : Approximation p ξ N a) : High p (a j y) 0 := by
  have hg := (h.near j y).mono (show 0 ≤ gain p from
    ((one_div_pos.mpr rp).trans gain_gt).le)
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

theorem Multiple.reflect (h : Function.Injective ρ) {y x : R} (hu : IsUnit x)
    (hx : Multiple S (ρ x) (ρ y)) : Multiple S x y := by
  obtain ⟨z, hz⟩ := hu.dvd (a := y)
  obtain ⟨b, hb, he⟩ := hx
  refine ⟨z, IsIntegral.tower_bot h ?_, hz⟩
  rw [hz, map_mul] at he
  rwa [(hu.map ρ).mul_left_cancel he]

include h hZ in
theorem stage {δ : Type*} [Fintype δ] (x z : S) (v : R)
    (hξ : ξ ∈ Fourier.D (PadicAlgCl p) p 1) (hp : IsUnit (p : R))
    (hv : (1 + μ (D.t 1) * μ (x ^ p + p * z)) * v = 1)
    (A : ℕ → PadicAlgCl p → R)
    (hs : ∀ j y, y ∉ H (PadicAlgCl p) p (N j) → A j y = 0)
    (j : ℕ) (hρ : Function.Injective ρ)
    (U : B) (he : U ^ (p ^ (N j)) = 1 + η (D.t 1) * η (x ^ p + p * z))
    (E : Subfield (PadicAlgCl p)) (i : ℤ_[p] →+* E)
    (hi : ∀ r, E.subtype (i r) = algebraMap ℚ_[p] (PadicAlgCl p) (PadicInt.Coe.ringHom r))
    (ψ : ℤ_[p] →+* S) (φ : E →+* B)
    (hc : ∀ r, φ (i r) = η (ψ r)) (hE : ξ ∈ E)
    (σ : δ → PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (t : δ → ℕ)
    (C : ℕ → δ → PadicAlgCl p → E)
    (hC : ∀ m ≤ j, ∀ l y, E.subtype (C m l y) = twist (a m) (σ l).toAlgHom.toRingHom (t l) y)
    (w : δ → B) (hw : ∀ l, IsIntegral S (w l)) (hw' : (∑ l, w l) * η (D.t 2) = (p : B))
    (hw₁ : ∀ l, Multiple S ((p : B) * η (D.t 4) ^ 2) (w l * η (D.t 1)))
    (hA : ∀ m ≤ j, ∀ y ∈ H (PadicAlgCl p) p (N j),
      ρ (A m y) = ∑ l, w l * (φ (C m l y) * U ^ (Z.code (N j) y))) :
    (∀ y, IsIntegral S (A j y)) ∧
    (∃ c : R, IsIntegral S c ∧
      (∑ y ∈ H (PadicAlgCl p) p (N j), A j y) - (p : R) * μ x = (p : R) * (μ (D.t 4) ^ 2 * c)) ∧
    (∀ n m l, m ≤ j → l ≤ j → N n ≤ m → N n ≤ l →
      ∀ y, IntegralBound S p n (A m y - A l y)) ∧
    (∀ n : ℕ, (n : ℝ) ≤ (degree p * speed p - 1) * N j - 2 * degree p →
      IntegralBound S p n (tuples (H (PadicAlgCl p) p (N j))
        (ι := Fin (degree p)) (Z.weight v) (A j))) := by
  have hu : IsIntegral S U := IsIntegral.of_pow (pow_pos ppos (N j))
    (he.symm ▸ (isIntegral_one.add (isIntegral_algebraMap.mul isIntegral_algebraMap)))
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
  · suffices Multiple S ((p : R) * μ (D.t 4) ^ 2)
        ((∑ y ∈ H (PadicAlgCl p) p (N j), A j y) - (p : R) * μ x) by
      simpa only [Multiple, mul_assoc] using this
    apply Multiple.reflect hρ (hp.mul ((unit_root D hp 4).pow _))
    have ht : ρ ((p : R) * μ x) = ∑ l, w l * (η (D.t 2) * η x) := by
      rw [map_mul, map_natCast, ← IsScalarTower.algebraMap_apply, ← sum_mul, ← mul_assoc, hw']
    rw [map_sub, map_sum, ht, map_mul, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply,
      sum_congr rfl (hA j le_rfl), sum_comm, ← sum_sub_distrib]
    apply Multiple.sum
    intro l _
    rw [← mul_sum, ← mul_sub]
    obtain ⟨b, hb', he⟩ := near_branch D hb E i hi ψ φ hc h Z hZ j x z U hu he hE (σ l)
      (t l) (C j l) (hC j le_rfl l)
    rw [he, ← mul_assoc]
    exact (hw₁ l).mul hb'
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
    have hwt (t : Fin (degree p) → PadicAlgCl p) : ρ (Z.weight v t) = Z.weight (ρ v) t :=
      map_pow _ _ _
    simp only [hwt]
    exact h.projected Z j n hn U (ρ v) hu hu' E i hi ψ φ hc σ t (C j)
      (hC _ le_rfl) w hw _ (hA _ le_rfl)

end ScottishTwenty.Fourier
end
