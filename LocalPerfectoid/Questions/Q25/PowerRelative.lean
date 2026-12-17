module

public import LocalPerfectoid.Questions.Q25.PowerDenom
public import LocalPerfectoid.Questions.Q25.PowerGeneric
public import LocalPerfectoid.Questions.Q25.PowerReduction
public import LocalPerfectoid.Questions.Q25.ApproxBasis
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniqueFactorization

/-! # Noether normalization and regular denominators on the special fibre -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open _root_.MvPowerSeries

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsDomain A] (hA : IsAffinoidAlgebra K A) {n : ℕ}
    (g : ↥(Disc.Tate (Fin n) K) →ₐ[K] A) (hi : Injective g) (hf : g.Finite)

local notation "T" => Disc.Tate (Fin n) K
local notation "C" => CanonicalReduction (Disc.Tate (Fin n) K)
local notation "D" => CanonicalReduction A
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)
local notation "ρ" => g.reductionMap isAffinoidAlgebra_tate hA

include hi hf in
theorem regular_image {x : C} (hx : x ≠ 0) : ρ x ∈ nonZeroDivisors D := by
  have := tate_domain K n
  have hf' : g.toRingHom.Finite := hf
  have hg {a : T} (ha : a ≠ 0) {b : A} (h : g a * b = 0) : b = 0 :=
    (mul_eq_zero.mp h).resolve_left ((map_ne_zero_iff g hi).mpr ha)
  have hr (y : D) (hy : ρ x * y = 0) : y = 0 :=
    ((g.reductionMap_mul_eq_zero_iff isAffinoidAlgebra_tate hA
      hf'.to_isIntegral hg x y).mp hy).resolve_left hx
  exact mem_nonZeroDivisors_iff.mpr ⟨hr, fun y hy ↦ hr y (by rwa [mul_comm])⟩

theorem finite_component {B E : Type} [CommRing B] [CommRing E] (φ : B →+* E)
    (hφ : φ.Finite) (hr : ∀ {x}, x ≠ 0 → φ x ∈ nonZeroDivisors E) (j : minimalPrimes E) :
    ∃ u : B →+* (E ⧸ j.val), Injective u ∧ u.Finite := by
  let u := (Ideal.Quotient.mk j.val).comp φ
  refine ⟨u, ?_, (RingHom.Finite.of_surjective _
    (Ideal.Quotient.mk_surjective (I := j.val))).comp hφ⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  have hmem : φ x ∈ j.val := Ideal.Quotient.eq_zero_iff_mem.mp hx
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hmem j.property (hr hn)

include hA hi hf in
theorem regular_multiple {a : A} (ha : a ≠ 0) :
    ∃ h : powerBoundedSubring A, IsLeftRegular (r h) ∧ a ∣ (h : A) := by
  obtain ⟨b, hb, hdiv⟩ := divides_map g.toRingHom hf a ha
  have hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  obtain ⟨c, hc, _⟩ := normalise hT b
    (by rw [TauCeti.MvPowerSeries.supSeminorm_eq_norm]; exact norm_pos_iff.mpr hb)
  let v : powerBoundedSubring T := ⟨c * b, mem_powerBoundedSubring.mpr
    (hT.isPowerBounded_iff_supSeminorm_le_one.mpr hc.le)⟩
  have hv : Ideal.Quotient.mk (topologicallyNilpotentIdeal T) v ≠ 0 := fun h ↦
    hc.ge.not_gt (hT.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h))
  refine ⟨g.powerBoundedMap hT hA v, ?_, ?_⟩
  · rw [← AlgHom.reductionMap_mk]
    exact (isRegular_iff_mem_nonZeroDivisors.mpr (regular_image hA g hi hf hv)).left
  · rw [AlgHom.coe_powerBoundedMap]
    change a ∣ g (c * b)
    rw [map_mul]
    exact dvd_mul_of_dvd_right hdiv _

end ScottishTwentyFive.Eventual.EqualChar
end
