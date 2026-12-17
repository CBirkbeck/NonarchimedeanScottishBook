module

public import LocalPerfectoid.Questions.Q25.StrictGlue
public import LocalPerfectoid.Questions.Q25.StrictPresentation
public import LocalPerfectoid.Questions.Q25.RankDomain
public import TauCeti.RingTheory.Affinoid.NoetherNormalization

/-! # The distinguished-presentation theorem from generic reduction ranks -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries
open _root_.MvPowerSeries

/-- Only finite injective maps from polydiscs to affinoid domains occur
in the rank comparison, irrespective of the components of the algebra
to which the criterion will be applied. -/
def Ranks (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [IsDomain A] (hA : IsAffinoidAlgebra K A)
    (n : ℕ) (g : ↥(Disc.Tate (Fin n) K) →ₐ[K] A), Injective g → g.Finite → RankBound hA g

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A) (H : Ranks K)
    {n : ℕ} (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A) (hπ : Surjective π)

local notation "s" => supSeminorm K
local notation "T" => Disc.Tate (Fin n) K

include H hπ hA in
theorem over_presentation [IsDomain A] : IntegralGenerators π := by
  obtain ⟨d, ι, hι, hi, hf⟩ := π.exists_norm_eq_finite_injective_comp hπ
  let := hA.residueNormedCommRing
  let := hA.residueNormedAlgebra
  let := hA.isUltrametricDist_residueNormedCommRing
  let := hA.completeSpace_residueNormedCommRing
  obtain ⟨I, hI, v, hv, hs⟩ := domain hA (π.comp ι) hi hf (H A hA d _ hi hf)
  refine ⟨I, hI, v, hv, fun x hx ↦ ?_⟩
  obtain ⟨a, ha, he⟩ := hs x hx
  exact ⟨fun i ↦ ι (a i), fun i ↦ (hι _).trans_le (ha i), he⟩

include H hπ hA in
theorem reduced [IsReduced A] [Nontrivial A] : IntegralGenerators π := by
  apply glue hA π
  intro j
  have : j.val.IsPrime := j.property.1.1
  exact over_presentation (hA.quotient j.val) H _
    ((Ideal.Quotient.mkₐ_surjective K j.val).comp hπ)

include H hA in
theorem integral_lifts [IsReduced A] [Nontrivial A] :
    ∃ (J : Type) (_ : Fintype J) (v : ↥(Disc.Tate J K) →ₐ[K] A),
      ∀ x, s x ≤ 1 → ∃ t, s t ≤ 1 ∧ v t = x := by
  obtain ⟨d, u, hu⟩ := (isAffinoidAlgebra_iff _ _).mp hA
  let := hA.residueNormedCommRing
  let := hA.residueNormedAlgebra
  let := hA.isUltrametricDist_residueNormedCommRing
  let := hA.completeSpace_residueNormedCommRing
  exact presentation hA u (reduced hA H u hu)

end ScottishTwentyFive.Eventual.Stable
end
