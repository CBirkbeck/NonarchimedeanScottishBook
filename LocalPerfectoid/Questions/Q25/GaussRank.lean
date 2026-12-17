module

public import LocalPerfectoid.Questions.Q25.GaussFamily
public import LocalPerfectoid.Questions.Q25.RankCriterion

/-! # The bounded criterion from stability of Gauss fraction fields -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries TauCeti.Perfectoid
open _root_.MvPowerSeries

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) {n : ℕ} (g : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)

local notation "s" => supSeminorm K
local notation "T" => Disc.Tate (Fin n) K
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)
local notation "redT" => Ideal.Quotient.mk (topologicallyNilpotentIdeal (Disc.Tate (Fin n) K))
local notation "ρ" => g.reductionMap isAffinoidAlgebra_tate hA

theorem rank_of_unit_family {I : Type} [Fintype I]
    (v : I → A) (hv : ∀ i, s (v i) = 1)
    (h : ∀ a : I → T, ∀ i, ‖a i‖ ≤ s (∑ j, g (a j) * v j))
    (hd : ∀ w : Option I → A, ¬ Independent g.toRingHom w) :
    RankBound hA g := by
  have hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  let t (i : I) : powerBoundedSubring A := ⟨v i, mem_powerBoundedSubring.mpr
    (hA.isPowerBounded_iff_supSeminorm_le_one.mpr (hv i).le)⟩
  refine ⟨I, inferInstance, fun i ↦ r (t i), ?_, hd⟩
  intro c hc i
  choose y hy using fun j ↦ Ideal.Quotient.mk_surjective (c j)
  have he : r (∑ j, g.powerBoundedMap hT hA (y j) * t j) = 0 := by
    simp only [map_sum, map_mul, ← AlgHom.reductionMap_mk, hy]
    exact hc
  have hlt := hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have hl : s (∑ j, g (y j) * v j) < 1 := by
    change s ((powerBoundedSubring A).subtype (∑ j, g.powerBoundedMap hT hA (y j) * t j)) < 1 at hlt
    simpa only [map_sum, map_mul, Subring.coe_subtype, AlgHom.coe_powerBoundedMap, t] using hlt
  rw [← hy, Ideal.Quotient.eq_zero_iff_mem,
    hT.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one, supSeminorm_eq_norm]
  exact (h (fun j ↦ y j) i).trans_lt hl

theorem ranks (H : GaussStable K) : Ranks K := by
  intro A _ _ _ _ _ hA n g hi hf
  let U := Disc.Tate (Fin n) K
  let F := GaussFractionField (Fin n) K (fun _ ↦ 1)
  let L := FractionRing A
  let := g.toRingHom.toAlgebra
  have : IsScalarTower K U A := IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have : Module.Finite U A := hf
  have : FaithfulSMul U A := (faithfulSMul_iff_algebraMap_injective U A).mpr hi
  have hTL : Injective (algebraMap U L) := by
    rw [IsScalarTower.algebraMap_eq U A L]
    exact (IsFractionRing.injective A L).comp hi
  let : Algebra F L := (IsFractionRing.lift hTL).toAlgebra
  have : IsScalarTower U F L := IsScalarTower.of_algebraMap_eq (R := U) (S := F)
    (A := L) fun t ↦ (IsFractionRing.lift_algebraMap hTL t).symm
  have : Algebra.IsIntegral U A := Algebra.IsIntegral.of_finite U A
  have : FiniteDimensional F L := Module.Finite.of_isLocalization U A (nonZeroDivisors U)
  obtain ⟨v, hv, h⟩ := unit_family (L := L) (n := n) hA H
  exact rank_of_unit_family hA g v hv h (no_larger (L := L) (F := F) (R := U) (S := A))

variable [Nontrivial A] (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

include hf in
theorem criterion_of_gauss (H : GaussStable (CompletedAlgClosure K)) :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p :=
  criterion_of_ranks hA f hf p (ranks H)

end ScottishTwentyFive.Eventual.Stable
end
