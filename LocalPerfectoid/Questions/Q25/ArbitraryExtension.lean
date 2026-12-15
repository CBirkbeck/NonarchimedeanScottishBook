module

public import LocalPerfectoid.Questions.Q25.ScalarInvariance
public import LocalPerfectoid.Questions.Q25.TowerAction
public import LocalPerfectoid.Questions.Q25.PerfectBase

/-! # Invariance for arbitrary finite extensions of the ground field -/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual.Scalar
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    (M : Type) [Field M] [Algebra K M] [FiniteDimensional K M]

section Tower
variable (L : Type) [NontriviallyNormedField L] [NormedAlgebra K L]
    [Algebra M L] [IsScalarTower K M L] [FiniteDimensional K L]
    [FiniteDimensional M L] [IsGalois M L]

local notation "B" => M ⊗[K] A
local notation "D" => L ⊗[K] A

omit [IsUltrametricDist A] [CompleteSpace A] in
set_option maxHeartbeats 1200000 in
include hf in
/-- For a tower K ⊆ M ⊆ L with L/M Galois, compare the limits on
the two larger scalar extensions using only the norm over K. -/
theorem relative_iff :
    let hB := hA.of_algHom_finite (embed M) (finite M)
    letI := hB.residueNormedCommRing
    letI := hB.isUltrametricDist_residueNormedCommRing
    let hD := hA.of_algHom_finite (embed L) (finite L)
    letI := hD.residueNormedCommRing
    letI := hD.isUltrametricDist_residueNormedCommRing
    AffinoidLimit (extend M f).toRingHom p ↔ AffinoidLimit (extend L f).toRingHom p := by
  let hB : IsAffinoidAlgebra K B := hA.of_algHom_finite (embed M) (finite M)
  let hD : IsAffinoidAlgebra K D := hA.of_algHom_finite (embed L) (finite L)
  let := hB.residueNormedCommRing
  let := hB.residueNormedAlgebra
  let := hB.isUltrametricDist_residueNormedCommRing
  let := hB.completeSpace_residueNormedCommRing
  let := hD.residueNormedCommRing
  let := hD.residueNormedAlgebra
  let := hD.isUltrametricDist_residueNormedCommRing
  let := hD.completeSpace_residueNormedCommRing
  have := hD.isNoetherianRing
  have := (injective (K := K) (A := A) M).nontrivial
  let := relative (K := K) (A := A) M L
  have : @ContinuousConstSMul Gal(L/M) D _ (relative (K := K) (A := A) M L).toSMul :=
    ⟨fun s ↦ hD.continuous_algHom (Algebra.TensorProduct.map
      (s.restrictScalars K).toAlgHom (AlgHom.id K A))⟩
  let r := (extend M f).restrictScalars K
  let s := (extend L f).restrictScalars K
  constructor
  · exact scalar_ascent hB hD r s (baseMap M L) p M Algebra.TensorProduct.includeLeft
      (fun a l ↦ relative_tmul M L a l 1) (extend_finite M f hf) (extend_finite L f hf)
      (baseMap_finite M L).to_isIntegral (baseMap_injective M L)
      (baseMap_commutes M L f) (baseMap_invariants M L)
  · exact descent hB hD r s (baseMap M L) p Gal(L/M)
      (extend_finite M f hf) (extend_finite L f hf)
      (baseMap_finite M L).to_isIntegral (baseMap_injective M L)
      (baseMap_commutes M L f) (baseMap_fixed M L) (baseMap_invariants M L)

end Tower

include hf in
/-- The stationary affinoid limit is perfectoid exactly when it is so
after arbitrary finite scalar extension. The topology upstairs is the
canonical affinoid topology as a finite algebra over the original ring. -/
theorem arbitrary_extension_iff :
    let hB := hA.of_algHom_finite (embed M) (finite M)
    letI := hB.residueNormedCommRing
    letI := hB.isUltrametricDist_residueNormedCommRing
    AffinoidLimit f.toRingHom p ↔ AffinoidLimit (extend M f).toRingHom p := by
  apply via_closure K p M
  intro L _ _ _ _ _ _ _ _
  exact (finite_extension_iff hA f hf p L).trans (relative_iff hA f hf p M L).symm

end ScottishTwentyFive.Eventual.Scalar
end
