module

public import LocalPerfectoid.Questions.Q25.ResidueCriterion
public import LocalPerfectoid.Questions.Q25.LiftRank

/-! # One rank-one completed residue field for each generic point of the reduction -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

local notation "σ" => f.toRingHom

open ScottishEighteen ScottishTwentyOne.Tilde

variable [IsTateRing A] [IsReduced A] (hi : Injective f)
    {π : A} (hπ : IsPseudoUniformizer π)

local notation "L" => Affinoid.Limit hA f hf hi hπ
local notation "D" => CanonicalReduction A
local notation "e" => Affinoid.embedding hA f hf hi
local notation "ι" => Analytic.inclusion (A := fun _ ↦ A) (step σ) e hπ
local notation "P" => Affinoid.presentation hA f hf hi hπ

omit [Nontrivial A] in
/-- There is a rank-one lift through the initial projection for every
generic point. The points can be chosen independently of the prime. -/
theorem generic_family :
    ∃ v : minimalPrimes D → spa (powerBoundedSubring L), ∀ q,
      @ValuativeRel.IsRankLeOne _ _ (v q).val.toValuativeRel ∧
      (canonicalSpecialization (ScottishTwentyOne.Tilde.pull (ι 0) ((P).continuous 0)
      (v q))).asIdeal = q.val := by
  have := hA.isUniform
  exact Classical.axiomOfChoice fun q ↦ lift_generic_rank_one (ι 0)
    (Analytic.closed (A := fun _ ↦ A) (step σ) e hπ 0).isEmbedding q

/-- Test *any* choice of a single lift of each generic point. The residue
fields carry their valuation topologies. -/
theorem finite_residues_iff (v : minimalPrimes D → spa (powerBoundedSubring L))
    (hv : ∀ q, (canonicalSpecialization (ScottishTwentyOne.Tilde.pull (ι 0) ((P).continuous 0)
      (v q))).asIdeal = q.val) :
    (∀ q, letI := (isAnalyticPoint_of_isTateRing (v q).val).isTateRing_residueFieldCompletion
            ((mem_spa_iff _ _).mp (v q).property).1
          IsPerfectoidTateRing p (residueFieldValuation (v q).val).Completion) ↔
      IsPerfectoidTateRing p L := by
  refine ⟨fun H ↦ ?_, fun h q ↦ perfectoid_residue p (v q)⟩
  apply (Affinoid.affinoid_iff_limit hA f hf hi p hπ).mp
  apply (Stable.affinoid_iff p hA f hf).mpr
  apply (condition_iff hA f p).mpr
  apply (Affinoid.reduction_criterion hA f hf hi p).mpr
  apply of_generic_powers hA f hf hi p
  obtain ⟨E, hE⟩ := Affinoid.paths hA f hf hi hπ
  intro q
  refine ⟨E (v q), ?_, residue_approx σ (ι) (P).continuous
    (Analytic.compatible (A := fun _ ↦ A) (step σ) e hπ) (P).dense p (v q) (H q) _ (hE _)⟩
  have he : (E (v q)).val 0 = ScottishTwentyOne.Tilde.pull (ι 0) ((P).continuous 0) (v q) := by
    apply Subtype.ext
    rw [ScottishTwentyOne.Tilde.pull, spaComap_val]
    exact hE _ 0
  rw [he, hv]

end ScottishTwentyFive.Eventual.Local
end
