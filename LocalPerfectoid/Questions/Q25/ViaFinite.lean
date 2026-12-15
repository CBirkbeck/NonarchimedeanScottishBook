module

public import LocalPerfectoid.Questions.Q25.ArbitraryExtension

/-! # A bounded test via a presentation after arbitrary finite extension -/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

include hA hf in
theorem transfer_iso {B : Type}
    [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) (g : B →ₐ[K] B) (hg : g.Finite)
    (q : A ≃ₐ[K] B) (hc : ∀ x, q (f x) = g (q x)) :
    AffinoidLimit g.toRingHom p → AffinoidLimit f.toRingHom p := by
  let t : MulSemiringAction Unit B := MulSemiringAction.compHom B (1 : Unit →* (B ≃+* B))
  have : @ContinuousConstSMul Unit B _ t.toSMul := ⟨fun _ ↦ continuous_id⟩
  exact descent hA hB f g q.toAlgHom p Unit hf hg
    (RingHom.isIntegral_of_surjective _ q.surjective) q.injective hc
    (fun _ _ ↦ rfl) (fun y _ ↦ q.surjective y)

variable {M : Type} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [NormedAlgebra K M] [FiniteDimensional K M]

set_option maxHeartbeats 1200000 in
include hf in
theorem via_finite (hM : IsAffinoidAlgebra M (M ⊗[K] A)) :
    letI := hM.residueNormedCommRing
    letI := hM.residueNormedAlgebra
    letI := hM.isUltrametricDist_residueNormedCommRing
    letI := hM.completeSpace_residueNormedCommRing
    ∀ {I : Type} [Fintype I] (π : ↥(Disc.Tate I M) →ₐ[M] M ⊗[K] A),
      Surjective (π.powerBoundedMap (isAffinoidAlgebra_tate (K := M) (σ := I)) hM) →
        (AffinoidLimit f.toRingHom p ↔ Condition hA f p) := by
  have := perfectoid_extension K M p
  have := (Scalar.injective (K := K) (A := A) M).nontrivial
  let hB : IsAffinoidAlgebra K (M ⊗[K] A) :=
    hA.of_algHom_finite (Scalar.embed M) (Scalar.finite M)
  let e := Scalar.extend M f
  have he := Scalar.extend_finite M f hf
  have hu : letI := hM.residueNormedCommRing
      letI := hM.isUltrametricDist_residueNormedCommRing
      AffinoidLimit e.toRingHom p → AffinoidLimit f.toRingHom p := by
    let := hM.residueNormedCommRing
    let := hM.residueNormedAlgebra
    let := hM.isUltrametricDist_residueNormedCommRing
    let := hM.completeSpace_residueNormedCommRing
    let := Scalar.restrictNorm hM
    have h := Scalar.arbitrary_extension_iff hA f hf p M
    intro H
    apply h.mpr
    let j := AlgEquiv.refl (R := K) (A₁ := M ⊗[K] A)
    let := hB.residueNormedCommRing
    let := hB.residueNormedAlgebra
    let := hB.isUltrametricDist_residueNormedCommRing
    let := hB.completeSpace_residueNormedCommRing
    exact @transfer_iso K _ _ _ _ _ _ _ _ _ hB (e.restrictScalars K) he p _ _ _
      hM.residueNormedCommRing (Scalar.restrictNorm hM) hM.isUltrametricDist_residueNormedCommRing
      hM.completeSpace_residueNormedCommRing hB (e.restrictScalars K) he j (fun _ ↦ rfl) H
  let := hM.residueNormedCommRing
  let := hM.residueNormedAlgebra
  let := hM.isUltrametricDist_residueNormedCommRing
  let := hM.completeSpace_residueNormedCommRing
  let := Scalar.restrictNorm hM
  intro I _ π hπ
  have hcond := condition_ascent hA hB hM f e (Scalar.embed M) p
    (Scalar.finite M).to_isIntegral (Scalar.commutes M f)
  exact ⟨necessary hA f p hf, hu ∘ (affinoid_iff hM e p he π hπ).mpr ∘ hcond⟩

end ScottishTwentyFive.Eventual
end
