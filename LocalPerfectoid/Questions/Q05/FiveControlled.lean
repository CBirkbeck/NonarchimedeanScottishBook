module

public import LocalPerfectoid.Questions.Q05.FiveBasic
public import LocalPerfectoid.Shared.NineBound
import Mathlib.Tactic.Ring

@[expose] public section
namespace ScottishFive

open scoped nonZeroDivisors
open ScottishNine TauCeti.Localization

section

variable {C D : Type*} [CommRing C] [CommRing D] (σ : C →+* D) (g : ℕ → D)

private theorem controlled_branches_aux {p M L k : ℕ}
    (hp : (p : D) ∈ nonZeroDivisors D) (x : branches σ g)
    (h₁ : (p : C)^k ∣ (p : C)^M * head σ g x)
    (h₂ : ∀ i, (p : D)^k ∣ (p : D)^M * branch σ g i x)
    (hL : ∀ (i k : ℕ) (y : D), g i ∣ (p : D)^k * y → g i ∣ (p : D)^L * y) :
    (p : branches σ g)^k ∣ (p : branches σ g)^(M+L) * x := by
  obtain ⟨a, ha⟩ := h₁
  choose b hb using h₂
  have he (i : ℕ) :
      (p : D)^k * (b i - σ a) = (p : D)^M * (branch σ g i x - σ (head σ g x)) := by
    rw [mul_sub, mul_sub, ← hb]
    have h := congrArg σ ha
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast] at h
    rw [h]
  have hp' := (nonZeroDivisors D).pow_mem hp k
  have hmem : ((p : C)^L * a, fun i ↦ (p : D)^L * b i) ∈ branches σ g := by
    constructor
    · intro i
      change g i ∣ (p : D)^L * b i - σ ((p : C)^L * a)
      rw [map_mul, map_pow, map_natCast, ← mul_sub]
      apply hL i k
      rw [he]
      exact dvd_mul_of_dvd_right (x.property.1 i) _
    · refine x.property.2.subset fun i hi ↦ ?_
      change (p : D)^L * b i ≠ σ ((p : C)^L * a) at hi
      change branch σ g i x ≠ σ (head σ g x)
      intro hh
      have e := he i
      rw [hh, sub_self, mul_zero] at e
      have e' := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hp').1 _ e)
      exact hi (by rw [map_mul, map_pow, map_natCast, e'])
  let y : branches σ g := ⟨_, hmem⟩
  refine ⟨y, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change head σ g ((p : branches σ g)^(M+L) * x) = head σ g ((p : branches σ g)^k * y)
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, pow_add, mul_right_comm, ha]
    change _ = (p : C)^k * ((p : C)^L * a)
    ring
  · funext i
    change branch σ g i ((p : branches σ g)^(M+L) * x) =
      branch σ g i ((p : branches σ g)^k * y)
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, pow_add, mul_right_comm, hb]
    change _ = (p : D)^k * ((p : D)^L * b i)
    ring

theorem controlled_branches [IsNoetherianRing D] {p : ℕ}
    (hp : (p : D) ∈ nonZeroDivisors D)
    (hg : Pairwise fun i j ↦ IsCoprime
      (Ideal.Quotient.mk (Ideal.span {(p : D)}) (g i))
      (Ideal.Quotient.mk (Ideal.span {(p : D)}) (g j)))
    (hC : Controlled p C) (hD : Controlled p D) :
    Controlled p (branches σ g) := by
  obtain ⟨M, hM⟩ := hC
  obtain ⟨N, hN⟩ := hD
  obtain ⟨L, hL⟩ := congruence_bound _ hp g hg
  refine ⟨M+N+L, fun k x hx ↦ controlled_branches_aux σ g hp x ?_ ?_ hL⟩
  · rw [pow_add, mul_right_comm]
    exact dvd_mul_of_dvd_left (hM _ _ (hx.map _)) _
  · intro i
    rw [pow_add, mul_assoc]
    exact dvd_mul_of_dvd_right (hN _ _ (hx.map _)) _

end

end ScottishFive
