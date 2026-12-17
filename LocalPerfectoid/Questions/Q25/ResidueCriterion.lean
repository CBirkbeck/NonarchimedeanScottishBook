module

public import LocalPerfectoid.Questions.Q25.LocalCriterion
public import LocalPerfectoid.Questions.Q25.PerfectResidue

/-! # Detecting perfectoid dynamical limits on completed residue fields -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

local notation "σ" => f.toRingHom

/-- Perfectoidness of completed residue fields with their valuation topologies. -/
def Residues (p : ℕ) [Fact p.Prime] (B : Type) [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] : Prop :=
  ∀ v : spa (powerBoundedSubring B),
    letI := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp v.property).1
    IsPerfectoidTateRing p (residueFieldValuation v.val).Completion

section Reduced

variable [IsTateRing A] [IsReduced A] (hi : Injective f)
    {π : A} (hπ : IsPseudoUniformizer π)

local notation "L" => Affinoid.Limit hA f hf hi hπ

/-- The residue criterion for the separated completion of the dynamical tower. -/
theorem residues_iff : Residues p L ↔ IsPerfectoidTateRing p L := by
  refine ⟨fun H ↦ ?_, fun h ↦ perfectoid_residue p⟩
  apply (Affinoid.affinoid_iff_limit hA f hf hi p hπ).mp
  apply (Stable.affinoid_iff p hA f hf).mpr
  exact (path_iff hA f hf p).mp (pathPowers_of_residues hA f hf hi hπ p H)

end Reduced

/-- Even if some components disappear and nilpotents are present, test
the separated completion of any stabilized reduced image. -/
theorem image_residues_iff (n : ℕ) (hn : equations f n = equations f (n + 1)) :
    letI := hA.isClosed_ideal (equations f n)
    letI := reduced f n
    letI := IsTateRing.of_normedAlgebra K (Q f n)
    ∀ {π : Q f n} (hπ : IsPseudoUniformizer π),
      Residues p (Affinoid.Limit (hA.quotient _) (next f n) (Eventual.finite f n hf)
        (injective f n hn) hπ) ↔ Condition hA f p := by
  let := hA.isClosed_ideal (equations f n)
  let := reduced f n
  let := nontrivial f n
  let := IsTateRing.of_normedAlgebra K (Q f n)
  intro π hπ
  exact (residues_iff (hA.quotient _) (next f n) (Eventual.finite f n hf) p
    (injective f n hn) hπ).trans
      (((Affinoid.affinoid_iff_limit (hA.quotient _) (next f n) (Eventual.finite f n hf)
        (injective f n hn) p hπ).symm.trans (image_iff hA f n p).symm).trans
          (Stable.affinoid_iff p hA f hf))

end ScottishTwentyFive.Eventual.Local
end
