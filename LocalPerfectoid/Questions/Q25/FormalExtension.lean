module

public import LocalPerfectoid.Questions.Q25.FormalOrbit

/-! # Dynamical tests on an iterate image after finite extension of scalars -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct
open scoped NormedField Valued

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A)
    (hf : f.Finite) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    {L : Type} [NontriviallyNormedField L] [NormedAlgebra K L] [FiniteDimensional K L]

set_option maxHeartbeats 1200000 in
include hf in
/-- A sufficient condition on the finite extension, using its own
affinoid norm and its own canonical reduction, transfers to the base. -/
theorem via [IsUltrametricDist L] [CompleteSpace L]
    (hL : IsAffinoidAlgebra L (L ⊗[K] A)) :
    letI := hL.residueNormedCommRing
    letI := hL.residueNormedAlgebra
    letI := hL.isUltrametricDist_residueNormedCommRing
    letI := hL.completeSpace_residueNormedCommRing
    letI := (Scalar.injective (K := K) (A := A) L).nontrivial
    letI := perfectoid_extension K L p
    (Condition hL (Scalar.extend L f) p → AffinoidLimit (Scalar.extend L f).toRingHom p) →
      (AffinoidLimit f.toRingHom p ↔ Condition hA f p) := by
  have := perfectoid_extension K L p
  have := (Scalar.injective (K := K) (A := A) L).nontrivial
  let hB := hA.of_algHom_finite (Scalar.embed L) (Scalar.finite L)
  let e := Scalar.extend L f
  have he := Scalar.extend_finite L f hf
  let := hL.residueNormedCommRing
  let := hL.residueNormedAlgebra
  let := hL.isUltrametricDist_residueNormedCommRing
  let := hL.completeSpace_residueNormedCommRing
  let := Scalar.restrictNorm hL
  refine fun h ↦ ⟨necessary hA f p hf,fun H ↦ ?_⟩
  have hc := condition_ascent hA hB hL f e (Scalar.embed L) p
    (Scalar.finite L).to_isIntegral (Scalar.commutes L f) H
  have hu := h hc
  have hiff := Scalar.arbitrary_extension_iff hA f hf p L
  apply hiff.mpr
  let j := AlgEquiv.refl (R := K) (A₁ := L ⊗[K] A)
  let := hB.residueNormedCommRing
  let := hB.residueNormedAlgebra
  let := hB.isUltrametricDist_residueNormedCommRing
  let := hB.completeSpace_residueNormedCommRing
  exact @transfer_iso K _ _ _ _ _ _ _ _ _ hB (e.restrictScalars K) he p _ _ _
    hL.residueNormedCommRing (Scalar.restrictNorm hL) hL.isUltrametricDist_residueNormedCommRing
    hL.completeSpace_residueNormedCommRing hB (e.restrictScalars K) he j (fun _ ↦ rfl) hu

set_option maxHeartbeats 1500000 in
include hf in
/-- The dynamical substitution condition may be checked on *any*
reduced iterate image after *any* finite extension of scalars. -/
theorem polynomial_extension (m : ℕ) :
    letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
    ∀ {n : ℕ} (π : ↥(Disc.Tate (Fin n) L) →ₐ[L] L ⊗[K] Q f m), Surjective π →
      ∀ (k : ℕ), 0 < k → ∀ t : Fin n → powerBoundedSubring (Disc.Tate (Fin n) L),
      (∀ i, (Scalar.extend L (next f m) ^ k) (π (Disc.coord (K := L) i)) = π (t i)) →
      (∀ a ∈ (initialIdeal (K := L) (A := L ⊗[K] Q f m) (I := Fin n) π).radical,
        MvPolynomial.aeval (fun i ↦ Disc.red (t i)) a ∈ initialIdeal (K := L) (A := L ⊗[K] Q f m) (I := Fin n) π) →
      (AffinoidLimit f.toRingHom p ↔ Condition hA f p) := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have : CompleteSpace L := FiniteDimensional.completeSpace K L
  intro n π hπ k hk t ht hr
  have hL : IsAffinoidAlgebra L (L ⊗[K] Q f m) := isAffinoidAlgebra_tate.of_surjective π hπ
  let := hA.isClosed_ideal (equations f m)
  have := nontrivial f m
  apply of_image hA f hf p m
  apply (via (hA.quotient _) (next f m) (finite f m hf) p hL ?_).mpr
  let := hL.residueNormedCommRing
  let := hL.residueNormedAlgebra
  let := hL.isUltrametricDist_residueNormedCommRing
  let := hL.completeSpace_residueNormedCommRing
  have := (Scalar.injective (K := K) (A := Q f m) L).nontrivial
  have := perfectoid_extension K L p
  exact (polynomial_test hL π hπ (Scalar.extend L (next f m))
    (Scalar.extend_finite L _ (finite f m hf)) p k hk t ht hr).mpr

end ScottishTwentyFive.Eventual.Formal
end
