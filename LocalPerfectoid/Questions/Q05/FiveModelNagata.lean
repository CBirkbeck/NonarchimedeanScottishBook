module

public import LocalPerfectoid.Questions.Q05.FiveModel
public import Mathlib.RingTheory.LocalProperties.Reduced
public import LocalPerfectoid.Shared.NineBound
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.UniversallyJapanese

@[expose] public section

namespace ScottishFive
open scoped nonZeroDivisors
variable {W : Type*} [CommRing W] [IsReduced W]

section
variable (p : ℕ) (S : Type*) [CommRing S] [Algebra W S] [IsLocalization.Away (p : W) S]

/-- Finite normalization gives one common denominator for all integral elements. -/
private theorem common_denom [TauCeti.Ring.IsNagata W] :
    ∃ M : ℕ, ∀ z : S, IsIntegral W z →
      (algebraMap W S (p : W))^M * z ∈ (algebraMap W S).range := by
  have : Module.Finite W (integralClosure W S) :=
    TauCeti.Ring.IsNagata.finite_integralClosure_of_isLocalization
      (Submonoid.powers (p : W)) S
  let F (n : ℕ) : Submodule W (integralClosure W S) :=
    { carrier := {z | (algebraMap W S (p : W))^n * (z : S) ∈ (algebraMap W S).range}
      zero_mem' := by simp; exact ⟨0, map_zero _⟩
      add_mem' := by
        intro x y hx hy
        change (algebraMap W S (p : W))^n * ((x : S) + (y : S)) ∈ (algebraMap W S).range
        rw [mul_add]
        exact add_mem hx hy
      smul_mem' := by
        intro c x hx
        change (algebraMap W S (p : W))^n * (c • (x : S)) ∈ (algebraMap W S).range
        rw [Algebra.smul_def, mul_left_comm]
        exact mul_mem ⟨c, rfl⟩ hx }
  have mono : Monotone F := monotone_nat_of_le_succ fun n x hx => by
    change (algebraMap W S (p : W))^(n + 1) * (x : S) ∈ (algebraMap W S).range
    rw [pow_succ', mul_assoc]
    exact mul_mem ⟨_, rfl⟩ hx
  obtain ⟨M, hM⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian W (integralClosure W S)) ⟨F, mono⟩
  refine ⟨M, fun z hz => ?_⟩
  let y : integralClosure W S := ⟨z, hz⟩
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : W) z
  change y ∈ F M
  rw [show F M = F (max M n) from hM _ (le_max_left _ _)]
  exact mono (le_max_right _ _) (show y ∈ F n from ⟨a, ha.symm.trans (mul_comm _ _)⟩)

omit [IsReduced W] in
private theorem bounded_integral [IsNoetherianRing W] (hp : (p : W) ∈ W⁰)
    (k : ℕ) (x : W) (h : BoundedPowers p k x) :
    IsIntegral W (algebraMap W S x * (IsLocalization.Away.invSelf (p : W) : S)^k) := by
  obtain ⟨d, hd⟩ := h
  apply IsAlmostIntegral.isIntegral_of_nonZeroDivisors_le_comap _
    (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : W)) S)
  refine ⟨(p : W)^d, pow_mem hp _, fun n => ?_⟩
  obtain ⟨a, ha⟩ := hd n
  refine ⟨a, ?_⟩
  rw [Algebra.smul_def, mul_pow, ← pow_mul, ← mul_assoc, ← map_pow, ← map_mul,
      ha, map_mul, map_pow, mul_comm _ (algebraMap W S a), mul_assoc, ← mul_pow,
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]

end

theorem controlled_of_nagata [TauCeti.Ring.IsNagata W] (p : ℕ) (hp : (p : W) ∈ W⁰) :
    Controlled p W := by
  let S := Localization.Away (p : W)
  obtain ⟨M, hM⟩ := common_denom (W := W) p S
  refine ⟨M, fun k x hx => ?_⟩
  obtain ⟨a, ha⟩ := hM _ (bounded_integral p S hp k x hx)
  refine ⟨a, ?_⟩
  apply IsLocalization.injective S (Submonoid.powers_le.mpr hp)
  rw [map_mul, map_mul, ha, map_pow, map_pow, mul_comm _ (_ ^ M * _), mul_assoc,
    mul_assoc, mul_comm (_ ^ k) ((algebraMap W S _) ^ k),
    ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

set_option linter.concreteInstances false in
theorem controlled_of_finiteType [TauCeti.Ring.IsUniversallyJapanese ℤ]
    [Algebra.FiniteType ℤ W] (p : ℕ) (hp : (p : W) ∈ W⁰) : Controlled p W := by
  have : TauCeti.Ring.IsNagata W := TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType ℤ W
  exact controlled_of_nagata p hp

open ScottishNine

omit [IsReduced W] in
theorem pull_nonZeroDivisors {V : Type*} [CommRing V] (f : W →+* V)
    (hf : Function.Injective f) (p : ℕ) (hp : (p : V) ∈ V⁰) : (p : W) ∈ W⁰ := by
  rw [mem_nonZeroDivisors_iff_right] at *
  intro x hx
  apply hf
  rw [map_zero]
  refine hp _ ?_
  simpa only [map_mul, map_natCast, map_zero] using congrArg f hx

omit [IsReduced W] in
theorem trunc_nonZeroDivisors (g : ℕ → W) (N p : ℕ) (hp : (p : W) ∈ W⁰) :
    (p : trunc g N) ∈ nonZeroDivisors _ := by
  apply pull_nonZeroDivisors (trunc g N).subtype Subtype.val_injective p
  rw [mem_nonZeroDivisors_iff_right] at *
  intro z h
  refine Prod.ext (hp _ (congrArg (fun w : W × (ℕ → W) => w.1) h)) ?_
  exact funext fun i => hp _ (congrArg (fun w : W × (ℕ → W) => w.2 i) h)

omit [IsReduced W] in
theorem chart_nonZeroDivisors (T : Finset W) (s : W) (p : ℕ) (hp : (p : W) ∈ W⁰) :
    (p : chart T s) ∈ nonZeroDivisors _ := by
  apply pull_nonZeroDivisors (chart T s).val.toRingHom Subtype.val_injective p
  have hh : algebraMap W (Localization.Away s) (p : W) ∈ nonZeroDivisors _ :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) _ hp
  rwa [map_natCast] at hh

omit [IsReduced W] in
theorem chart_finiteType [Algebra.FiniteType ℤ W] (T : Finset W) (s : W) :
    Algebra.FiniteType ℤ (chart T s) := by
  exact @Algebra.FiniteType.trans ℤ W (chart T s) _ _ _ _ _ _
    (IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)) inferInstance
    (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))

set_option linter.concreteInstances false in
theorem controlled_chart [TauCeti.Ring.IsUniversallyJapanese ℤ] [Algebra.FiniteType ℤ W]
    (T : Finset W) (s : W) (p : ℕ) (hp : (p : W) ∈ W⁰) : Controlled p (chart T s) := by
  have : Algebra.FiniteType ℤ (chart T s) := chart_finiteType T s
  have : IsReduced (chart T s) := isReduced_of_injective (chart T s).val Subtype.val_injective
  have : TauCeti.Ring.IsNagata (chart T s) :=
    TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType ℤ (chart T s)
  exact controlled_of_nagata p (chart_nonZeroDivisors T s p hp)

end ScottishFive
