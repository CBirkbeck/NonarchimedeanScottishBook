module

public import LocalPerfectoid.Questions.Q25.ScalarAction
public import LocalPerfectoid.Questions.Q25.FiniteDescent
public import TauCeti.RingTheory.Affinoid.QuotientNorm

/-! # The generic test after a finite Galois scalar extension

The extension may be wildly ramified. A distinguished presentation on
the scalar extension suffices for the criterion on the original reduction.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual.Scalar
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]
    (hL : IsAffinoidAlgebra L (L ⊗[K] A))
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

local notation "B" => L ⊗[K] A

attribute [local instance] action

/-- The residue norm on the scalar extension is compatible with the
canonical action of the smaller field. -/
abbrev restrictNorm :
    letI := hL.residueNormedCommRing
    NormedAlgebra K B :=
  letI := hL.residueNormedCommRing
  letI := hL.residueNormedAlgebra
  { norm_smul_le := fun c x ↦ by
      rw [← algebraMap_smul L c x, norm_smul, norm_algebraMap'] }

include hA hf in
/-- Scalar descent needs no distinguished presentation. -/
theorem descends :
    letI := hL.residueNormedCommRing
    letI := hL.isUltrametricDist_residueNormedCommRing
    AffinoidLimit (extend L f).toRingHom p → AffinoidLimit f.toRingHom p := by
  let := hL.residueNormedCommRing
  let := hL.residueNormedAlgebra
  let := hL.isUltrametricDist_residueNormedCommRing
  let := hL.completeSpace_residueNormedCommRing
  let := restrictNorm hL
  have hB : IsAffinoidAlgebra K B := hA.of_algHom_finite (embed L) (finite L)
  have := hB.isNoetherianRing
  have : @ContinuousConstSMul Gal(L/K) B _ (action (K := K) (A := A) L).toSMul :=
    ⟨fun s ↦ hB.continuous_algHom (Algebra.TensorProduct.map s.toAlgHom (AlgHom.id K A))⟩
  exact descent hA hB f ((extend L f).restrictScalars K) (embed L) p Gal(L/K)
    hf (extend_finite L f hf) (finite L).to_isIntegral (injective L)
    (commutes L f) (fixed L) (invariants L)

variable [IsPerfectoidField p L]

set_option maxHeartbeats 1200000 in
include hA hf in
/-- Tests on the original and the extended canonical reductions give
the same answer, even for noninjective finite maps. -/
theorem criterion :
    letI := hL.residueNormedCommRing
    letI := hL.residueNormedAlgebra
    letI := hL.isUltrametricDist_residueNormedCommRing
    letI := hL.completeSpace_residueNormedCommRing
    letI := (injective (K := K) (A := A) L).nontrivial
    ∀ {I : Type} [Fintype I] (π : ↥(Disc.Tate I L) →ₐ[L] B),
      Surjective (π.powerBoundedMap (isAffinoidAlgebra_tate (K := L) (σ := I)) hL) →
        (AffinoidLimit f.toRingHom p ↔ Condition hA f p) ∧
        (AffinoidLimit f.toRingHom p ↔ Condition hL (extend L f) p) ∧
        (AffinoidLimit f.toRingHom p ↔ AffinoidLimit (extend L f).toRingHom p) := by
  let := hL.residueNormedCommRing
  let := hL.residueNormedAlgebra
  let := hL.isUltrametricDist_residueNormedCommRing
  let := hL.completeSpace_residueNormedCommRing
  let := restrictNorm hL
  have := (injective (K := K) (A := A) L).nontrivial
  intro I _ π hπ
  have hB : IsAffinoidAlgebra K B := hA.of_algHom_finite (embed L) (finite L)
  have hcond := condition_ascent hA hB hL f (extend L f) (embed L) p
    (finite L).to_isIntegral (commutes L f)
  have hab := affinoid_iff hL (extend L f) p (extend_finite L f hf) π hπ
  have ha := necessary hA f p hf
  have hd := descends hA f hf hL p
  exact ⟨⟨ha, hd ∘ hab.mpr ∘ hcond⟩, ⟨hcond ∘ ha, hd ∘ hab.mpr⟩,
    ⟨hab.mpr ∘ hcond ∘ ha, hd⟩⟩

end ScottishTwentyFive.Eventual.Scalar
end
