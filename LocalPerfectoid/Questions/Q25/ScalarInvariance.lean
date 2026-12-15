module

public import LocalPerfectoid.Questions.Q25.GaloisAscent

/-! # Invariance of perfectoidness of stationary towers under finite Galois extension -/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual.Scalar
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    (L : Type) [NontriviallyNormedField L] [NormedAlgebra K L]
    [FiniteDimensional K L] [IsGalois K L]

local notation "B" => L ⊗[K] A

attribute [local instance] action

set_option maxHeartbeats 1200000 in
include hf in
/-- Finite Galois scalar extension preserves and reflects perfectoid
affinoid limits, without hypotheses on the canonical reductions. -/
theorem finite_extension_iff :
    let hB := hA.of_algHom_finite (embed L) (finite L)
    letI := hB.residueNormedCommRing
    letI := hB.isUltrametricDist_residueNormedCommRing
    AffinoidLimit f.toRingHom p ↔ AffinoidLimit (extend L f).toRingHom p := by
  let hB : IsAffinoidAlgebra K B := hA.of_algHom_finite (embed L) (finite L)
  let := hB.residueNormedCommRing
  let := hB.residueNormedAlgebra
  let := hB.isUltrametricDist_residueNormedCommRing
  let := hB.completeSpace_residueNormedCommRing
  have := hB.isNoetherianRing
  have : @ContinuousConstSMul Gal(L/K) B _ (action (K := K) (A := A) L).toSMul :=
    ⟨fun s ↦ hB.continuous_algHom (Algebra.TensorProduct.map s.toAlgHom (AlgHom.id K A))⟩
  constructor
  · exact scalar_ascent hA hB f ((extend L f).restrictScalars K) (embed L) p K
      Algebra.TensorProduct.includeLeft (fun s l ↦ smul_pure L s l 1)
      hf (extend_finite L f hf) (finite L).to_isIntegral (injective L)
      (commutes L f) (invariants L)
  · exact descent hA hB f ((extend L f).restrictScalars K) (embed L) p Gal(L/K)
      hf (extend_finite L f hf) (finite L).to_isIntegral (injective L)
      (commutes L f) (fixed L) (invariants L)

end ScottishTwentyFive.Eventual.Scalar
end
