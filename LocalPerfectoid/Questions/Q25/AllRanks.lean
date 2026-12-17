module
public import LocalPerfectoid.Questions.Q25.GermBound
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Center
public import TauCeti.RingTheory.Huber.Henselian.Basic

/-! # A path test using all ranks, allowing infinitesimal comparisons -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

theorem unit_all (x : B) :
    IsUnit x ↔ ∀ z : spa S.plus, z.val.valuation x ≠ 0 := by
  have : IsHenselian B := isHenselian_of_completeSpace
  rw [isUnit_iff_forall_mem_spa_notMem_supp _ S.isRingOfIntegralElements]
  simp only [supp_eq_valuation_supp, Valuation.mem_supp_iff]
  exact ⟨fun h z ↦ h _ z.property, fun h z hz ↦ h ⟨z, hz⟩⟩

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
theorem nilpotent_all (x : B) :
    IsTopologicallyNilpotent x ↔ ∀ z : spa S.plus, z.val.valuation x < 1 := by
  refine ⟨fun h z ↦ ((isContinuous_def _).mp
    ((mem_spa_iff _ _).mp z.property).1).lt_one_of_isTopologicallyNilpotent h, fun h ↦ ?_⟩
  have hx : x ∈ powerBoundedSubring B := by
    apply mem_of_forall_vle_one (isOpen_powerBoundedSubring _)
    intro v hv
    have hv' : v ∈ spa S.plus := (mem_spa_iff S.plus v).mpr
      ⟨((mem_spa_iff _ _).mp hv).1, fun a ha ↦ ((mem_spa_iff _ _).mp hv).2 a
        (S.isRingOfIntegralElements.le_powerBoundedSubring ha)⟩
    rw [← valuation_le_iff, map_one]
    exact (h ⟨v, hv'⟩).le
  let P : Pair B := ⟨powerBoundedSubring B, isRingOfIntegralElements_powerBoundedSubring B⟩
  let b : powerBoundedSubring B := ⟨x, hx⟩
  suffices hb : b ∈ (topologicallyNilpotentIdeal B).radical from
    (mem_topologicallyNilpotentIdeal.mp ((isRadical_topologicallyNilpotentIdeal B) hb))
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro q ⟨hle, hq⟩
  obtain ⟨v, hv, he⟩ := (forall_isTopologicallyNilpotent_mem_iff_exists_mem_spa P q).mp
    (fun a ha ↦ hle (mem_topologicallyNilpotentIdeal.mpr ha))
  have hv' : v ∈ spa S.plus := (mem_spa_iff S.plus v).mpr
    ⟨((mem_spa_iff _ _).mp hv).1, fun a ha ↦ ((mem_spa_iff _ _).mp hv).2 a
      (S.isRingOfIntegralElements.le_powerBoundedSubring ha)⟩
  exact (he b).mp (h ⟨v, hv'⟩)

theorem parameter_all (x : B) :
    IsPseudoUniformizer x ↔ ∀ z : spa S.plus,
      z.val.valuation x ≠ 0 ∧ z.val.valuation x < 1 := by
  rw [isPseudoUniformizer_iff, unit_all S, nilpotent_all S, forall_and]

variable [IsUniform B] {π : B} (hπ : IsPseudoUniformizer π)

include hπ in
omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
/-- The extra small multiplier and all powers make the test valid at
higher-rank points, including when the plus ring is smaller than B°. -/
theorem pb_all (x : B) : IsPowerBounded x ↔
    ∀ (z : spa S.plus) (n : ℕ), z.val.valuation (π * x ^ n) ≤ 1 := by
  constructor
  · intro h z n
    have h' := (h.pow n).isTopologicallyNilpotent_mul hπ.isTopologicallyNilpotent
    rw [mul_comm]
    exact ((nilpotent_all S _).mp h' z).le
  intro h
  rw [isPowerBounded_iff]
  refine ((isBounded_singleton (↑hπ.isUnit.unit⁻¹ : B)).mul
    IsUniform.isBounded_powerBoundedSubring).subset ?_
  rintro _ ⟨n, rfl⟩
  have hm : π * x ^ n ∈ powerBoundedSubring B := by
    apply S.isRingOfIntegralElements.le_powerBoundedSubring
    have := S.isRingOfIntegralElements.isIntegrallyClosedIn
    apply mem_of_forall_vle_one S.isRingOfIntegralElements.isOpen
    intro v hv
    rw [← valuation_le_iff, map_one]
    exact h ⟨v, hv⟩ n
  exact ⟨_, Set.mem_singleton _, _, hm, by simp only [← mul_assoc, hπ.isUnit.val_inv_mul, one_mul]⟩

include hπ in
omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
theorem divisible_all (x d : B) (hd : IsUnit d) :
    (∃ b : B, IsPowerBounded b ∧ x = d * b) ↔
      ∀ (z : spa S.plus) (n : ℕ),
        z.val.valuation (π * x ^ n) ≤ z.val.valuation (d ^ n) := by
  obtain ⟨t, ht⟩ := hd.dvd (a := x)
  rw [show (∃ b : B, IsPowerBounded b ∧ x = d * b) ↔ IsPowerBounded t by
    refine ⟨?_, fun h ↦ ⟨t, h, ht⟩⟩
    rintro ⟨b, hb, he⟩
    rw [hd.mul_left_cancel (ht.symm.trans he)]
    exact hb]
  rw [pb_all S hπ, ht]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro n
  have hn := pos_of_ne_zero ((hd.pow n).map z.val.valuation).ne_zero
  rw [mul_pow, mul_left_comm, map_mul z.val.valuation (d ^ n)]
  exact (mul_le_mul_iff_right₀ hn).symm.trans (by rw [mul_one])

end ScottishTwentyFive.Eventual.Rigid
end
