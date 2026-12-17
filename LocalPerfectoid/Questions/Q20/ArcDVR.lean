module

public import LocalPerfectoid.Questions.Q20.ArcLift
public import LocalPerfectoid.Questions.Q20.Double
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Discrete valuations detect a possible failure of ordinary completion

A purely algebraic arc with nonconstant image in a DVR and finite residue
extension would give a finite ramified Swan extension by doubling the DVR.
There is no assumption that the map to the DVR is continuous or finite.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber TauCeti.Perfectoid IsLocalRing IsDiscreteValuationRing

variable {A B : Type} [CommRing A] [CommRing B]

/-- Integrally closed domains satisfy the square-cube condition. -/
theorem normal_swan (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    SwanSeminormal R := by
  intro x y h
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := (pow_eq_zero_iff (show 2 ≠ 0 by decide)).mp (by simpa using h.symm)
    exact ⟨0, by simp, by simp [hy]⟩
  obtain ⟨z, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (show 2 ≠ 0 by decide)).mp
    (show x ^ 2 ∣ y ^ 2 by rw [← h]; exact pow_dvd_pow x (by decide))
  have hz : z ^ 2 = x := mul_left_cancel₀ (pow_ne_zero 2 hx) (by
    rw [← mul_pow, ← h, pow_succ])
  exact ⟨z, hz, by rw [pow_succ, hz]⟩

variable [Algebra A B] [IsDomain B] [IsDiscreteValuationRing B]
local notation "j" => algebraMap A B
local notation "M" => maximalIdeal B

private lemma finite_layers [Module.Finite A (B ⧸ M)] (n : ℕ) :
    Module.Finite A (B ⧸ (M) ^ n) := by
  cases n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; infer_instance
  | succ n =>
    have h : (M) ^ (n + 1) ≤ M := Ideal.pow_le_self (Nat.succ_ne_zero _)
    refine Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ A h)
      (Ideal.Quotient.factor_surjective h) ?_ (IsNoetherian.noetherian _)
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : x ∈ M := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact show IsNilpotent _ from ⟨n + 1, by
      rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx' _)⟩

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A]

/-- Every abstract arc into a DVR at a maximal point with finite residue
extension is algebraically finite as soon as it has nonconstant image. -/
theorem dvr_finite (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    [Module.Finite A (B ⧸ M)]
    (h : A) (hh : j h ∈ M) (h₀ : j h ≠ 0) : Module.Finite A B := by
  have : ((M).comap j).IsMaximal := by
    have : (⊥ : Ideal (B ⧸ M)).IsMaximal := (Ideal.bot_quotient_isMaximal_iff (M)).mpr
      (maximalIdeal.isMaximal B)
    have hm := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap A (B ⧸ M)) (algebraMap_isIntegral_iff.mpr inferInstance) (⊥ : Ideal (B ⧸ M))
    have he : Ideal.comap (algebraMap A (B ⧸ M)) ⊥ = (M).comap j := by
      ext x
      rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_comap]
      exact Ideal.Quotient.eq_zero_iff_mem
    exact he ▸ hm
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible B
  obtain ⟨n, hn⟩ := associated_pow_irreducible h₀ hϖ
  have he : Ideal.span {j h} = (M) ^ n := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr hn
  have hne : Ideal.span {j h} ≠ ⊤ := fun heq ↦ (maximalIdeal.isMaximal B).ne_top
    (top_unique (heq ▸ (Ideal.span_singleton_le_iff_mem (M)).mpr hh))
  apply finite_of_arc p ((M).comap j) h hh (2 * n + 1) (by omega)
  · intro a ha
    apply Ideal.mem_span_singleton.mp
    have hab := Ideal.mem_map_of_mem j ha
    rw [Ideal.map_pow] at hab
    rw [← Ideal.span_singleton_pow, he, ← pow_mul, Nat.mul_comm]
    exact Ideal.pow_le_pow_right (Nat.le_add_right _ 1)
      (pow_le_pow_left Ideal.map_comap_le _ hab)
  · rw [he]; exact finite_layers n
  intro x hx
  have hx' : x ∈ ⨅ n : ℕ, Ideal.span {j h} ^ n := by
    apply Ideal.mem_iInf.mpr
    intro n
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr (hx n)
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain _ hne, Ideal.mem_bot] at hx'

/-- Doubling the valuation ring along its closed point gives a ramified
finite Swan extension, even without any finiteness assumption on the arc. -/
theorem arc_counterexample (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    [Module.Finite A (B ⧸ M)]
    (h : A) (hh : j h ∈ M) (h₀ : j h ≠ 0) :
    Module.Finite A (Double.ring A (M)) ∧ SwanSeminormal (Double.ring A (M)) ∧
      ¬Algebra.FormallyUnramified A (Double.ring A (M)) := by
  have := dvr_finite p h hh h₀
  apply Double.witness A (M) (normal_swan B) (maximalIdeal.isMaximal B).isPrime.isRadical
    (IsNoetherian.noetherian _)
  intro he
  have he' := congrArg Order.coheight (he.trans (pow_one (M)).symm)
  rw [coheight_pow_maximalIdeal, coheight_pow_maximalIdeal, Nat.cast_inj] at he'
  exact absurd he' (by decide)

end ScottishTwenty.Ordinary
end
