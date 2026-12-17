module
public import LocalPerfectoid.Questions.Q25.Generic

/-! # Computing the bound from the reduction alone -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Generic
open TauCeti Function Module

variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [PerfectRing k p]
    (F : Type*) [Field F] [CharP F p] [Algebra k F] [Algebra.EssFiniteType k F]

local notation "K" => RingHom.fieldRange (frobenius F p)

include k in
/-- Finite imperfection degree, without choosing a separating basis. -/
theorem degree : ∃ e, finrank K F = p ^ e := by
  let g : k →+* K := (algebraMap k F).codRestrict K fun a ↦ by
    obtain ⟨b, hb⟩ := PerfectRing.bijective_frobenius (R := k) (p := p) |>.2 a
    exact RingHom.mem_fieldRange.mpr ⟨algebraMap k F b, by rw [← hb, map_pow]; rfl⟩
  let : Algebra k K := g.toAlgebra
  have : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.EssFiniteType K F := .of_comp k K F
  have : IsPurelyInseparable K F := by
    rw [isPurelyInseparable_iff_pow_mem _ p]
    intro a
    exact ⟨1, ⟨a ^ p, RingHom.mem_fieldRange.mpr ⟨a, rfl⟩⟩, by rw [pow_one]; rfl⟩
  have := Ring.IsNagata.finite_integralClosure (R := K) F
  have : Module.Finite K F :=
    Module.Finite.of_surjective (integralClosure K F).val.toLinearMap
      (fun a ↦ ⟨⟨a, IsPurelyInseparable.isIntegral' K a⟩, rfl⟩)
  exact IsPurelyInseparable.finrank_eq_pow K F p

variable {D : Type*} [CommRing D] [Algebra k D] [Algebra.FiniteType k D]
    [CharP D p] [Ring.IsNagata D] [Nontrivial D] [IsReduced D]

local instance primeIdeal (i : minimalPrimes D) : i.val.IsPrime := i.property.1.1

local instance fieldChar (i : minimalPrimes D) : CharP (L i) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap D (L i)), CharP.cast_eq_zero D p, map_zero])

/-- Intrinsic p-rank of one component. -/
def pRank (i : minimalPrimes D) : ℕ :=
  Nat.log p (finrank (frobenius (L i) p).fieldRange (L i))

omit [Ring.IsNagata D] [Nontrivial D] [IsReduced D] in
include k in
theorem rank_eq (i : minimalPrimes D) :
    finrank (frobenius (L i) p).fieldRange (L i) = p ^ pRank p i := by
  have := ess i
  have : Algebra.EssFiniteType k (L i) := .comp k D (L i)
  obtain ⟨e, he⟩ := degree p k (L i)
  rw [pRank, he, Nat.log_pow hp.out.one_lt]

/-- The number of components times the maximal p-rank. -/
def steps (D : Type*) [CommRing D] [CharP D p] [Ring.IsNagata D] : ℕ :=
  letI := (minimalPrimes.finite_of_isNoetherianRing D).fintype
  Fintype.card (minimalPrimes D) * Finset.univ.sup (pRank p (D := D))

def Test (σ : D →+* D) : Prop :=
  ∀ (i : minimalPrimes D) (a : D), ∃ b : L i,
    algebraMap D (L i) ((σ ^ steps p D) a) = b ^ p

include k in
theorem criterion (σ : D →+* D) (hi : Injective σ) :
    Surjective (fun x : Tower σ ↦ x ^ p) ↔ Test p σ := by
  classical
  let := (minimalPrimes.finite_of_isNoetherianRing D).fintype
  have : Nontrivial (Total D) := (faithful (D := D)).nontrivial
  have : CharP (Total D) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap D (Total D)), CharP.cast_eq_zero D p, map_zero])
  have := finite_normalization (D := D)
  obtain ⟨ρ, hρ, hcomm⟩ := action σ hi
  let d := Finset.univ.sup (pRank p (D := D))
  have hd (i : minimalPrimes D) : ∃ e ≤ d, finrank (frobenius (L i) p).fieldRange (L i) = p ^ e :=
    ⟨pRank p i, Finset.le_sup (f := pRank p) (Finset.mem_univ i), rank_eq p k i⟩
  rw [Components.permutation_criterion L ρ p σ hρ faithful fractions hcomm hd]
  let j := algebraMap D (Total D)
  have comm (n : ℕ) (a : D) : j ((σ ^ n) a) = (ρ ^ n) (j a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' ρ]
      exact (hcomm _).trans (congrArg ρ ih)
  let n := steps p D
  constructor
  · intro h i a
    obtain ⟨y, hy⟩ := h (j a)
    exact ⟨y i, congrFun ((comm n a).trans hy) i⟩
  · intro h z
    suffices ∀ i, ∃ b : L i, (ρ ^ n) z i = b ^ p by
      choose b hb using this
      exact ⟨b, funext hb⟩
    intro i
    obtain ⟨τ, _, dep⟩ := Components.permutes L (ρ ^ n)
      (by rw [RingHom.coe_pow]; exact hρ.iterate _)
    obtain ⟨a, b, hab⟩ := fractions (τ i) (z (τ i))
    obtain ⟨u, hu⟩ := h i a
    obtain ⟨v, hv⟩ := h i b
    by_cases hb : j b (τ i) = 0
    · refine ⟨0, ?_⟩
      rw [dep i z 0 (by simpa [show algebraMap D (Total D) b (τ i) = 0 from hb] using hab.symm),
        map_zero, Pi.zero_apply, zero_pow hp.out.ne_zero]
    have hz : (ρ ^ n) (j b) i ≠ 0 := by
      have hs := dep i (j b * Pi.single (τ i) (j b (τ i))⁻¹) 1 (by simp [hb])
      rw [map_mul, Pi.mul_apply, map_one, Pi.one_apply] at hs
      exact left_ne_zero_of_mul_eq_one hs
    refine ⟨u / v, ?_⟩
    have hx := dep i (z * j b) (j a) (by
      rw [Pi.mul_apply, ← show j a (τ i) / j b (τ i) = _ from hab, div_mul_cancel₀ _ hb])
    rw [map_mul, Pi.mul_apply] at hx
    rw [div_pow, ← show j ((σ ^ n) a) i = _ from hu, ← show j ((σ ^ n) b) i = _ from hv,
      comm, comm]
    exact (eq_div_iff hz).mpr hx

end ScottishTwentyFive.Generic
end
