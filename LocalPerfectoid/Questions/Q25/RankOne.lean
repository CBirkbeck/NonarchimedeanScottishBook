module

public import LocalPerfectoid.Questions.Q25.ResiduePath

import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Microbial

/-! # It suffices to test completed residue fields at rank-one points -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open Function Topology

/-- Vertical generization to rank one, retaining all strict comparisons
in the direction required to descend a finite-level approximation. -/
theorem rank_one_above {B : Type} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [IsTateRing B] {P : Subring B} (v : spa P) :
    ∃ w : spa P, @ValuativeRel.IsRankLeOne B _ w.val.toValuativeRel ∧
      w.val ∉ Set.range trivialSection ∧
      ∀ a b : B, w.val.valuation a < w.val.valuation b →
        v.val.valuation a < v.val.valuation b := by
  have hc := ((mem_spa_iff _ _).mp v.property).1
  obtain ⟨w, h, hS, hR, hn⟩ := isMicrobial_iff_exists_specializes.mp
    ((isAnalyticPoint_of_isTateRing v.val).isMicrobial hc)
  refine ⟨⟨w, mem_spa_of_specializes_of_supp_eq v.property h hS hn⟩, hR, hn, ?_⟩
  intro a b hab
  exact lt_of_not_ge fun he ↦ hab.not_ge (valuation_le_of_specializes_of_supp_eq h hS he)

section Affinoid

open ScottishEighteen ScottishTwentyFive.Affinoid

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsReduced A] [IsTateRing A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite) (hi : Injective f)
    {π : A} (hπ : IsPseudoUniformizer π) (p : ℕ) [Fact p.Prime]

/-- Perfectoidness of the rank-one completed residue fields of the canonical
analytic limit implies the finite-level power approximation condition. -/
theorem pathPowers_of_rank_one
    (H : ∀ v : spa (powerBoundedSubring (Limit hA f hf hi hπ)),
      @ValuativeRel.IsRankLeOne _ _ v.val.toValuativeRel →
      letI := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion
        ((mem_spa_iff _ _).mp v.property).1
      IsPerfectoidTateRing p (residueFieldValuation v.val).Completion) :
    PathPowers f.toRingHom p := by
  intro x a m
  obtain ⟨E, hE⟩ := paths hA f hf hi hπ
  obtain ⟨v, rfl⟩ := E.surjective x
  let t := step f.toRingHom
  let e := embedding hA f hf hi
  let ι := Analytic.inclusion (A := fun _ ↦ A) t e hπ
  have P := presentation hA f hf hi hπ
  obtain ⟨w, hR, _, hw⟩ := rank_one_above v
  obtain ⟨n, b, c, h⟩ := residue_approx f.toRingHom ι P.continuous
    (Analytic.compatible (A := fun _ ↦ A) t e hπ) P.dense p w (H w hR) (E w) (hE w) a m
  refine ⟨n, b, c, ?_⟩
  rw [hE, valuation_lt_iff, comap_vlt, ← valuation_lt_iff] at h ⊢
  exact hw _ _ h

end Affinoid

end ScottishTwentyFive.Eventual.Local
end
