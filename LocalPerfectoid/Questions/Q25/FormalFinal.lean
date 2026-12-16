module

public import LocalPerfectoid.Questions.Q25.FormalIterate
public import LocalPerfectoid.Questions.Q25.FormalExtension

/-! # A bounded polynomial test after finite scalar extension -/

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

set_option maxHeartbeats 1300000 in
include hA hf in
/-- Use the canonical affinoid norm over the larger field on the right. -/
theorem scalar_iff [IsUltrametricDist L] [CompleteSpace L]
    (hL : IsAffinoidAlgebra L (L ⊗[K] A)) :
    letI := hL.residueNormedCommRing
    letI := hL.isUltrametricDist_residueNormedCommRing
    AffinoidLimit f.toRingHom p ↔ AffinoidLimit (Scalar.extend L f).toRingHom p := by
  let hB := hA.of_algHom_finite (Scalar.embed L) (Scalar.finite L)
  let e := (Scalar.extend L f).restrictScalars K
  have he : e.Finite := Scalar.extend_finite L f hf
  let j := AlgEquiv.refl (R := K) (A₁ := L ⊗[K] A)
  refine (Scalar.arbitrary_extension_iff hA f hf p L).trans ?_
  let := hB.residueNormedCommRing
  let := hB.residueNormedAlgebra
  let := hB.isUltrametricDist_residueNormedCommRing
  let := hB.completeSpace_residueNormedCommRing
  constructor
  · exact @transfer_iso K _ _ _ _ hL.residueNormedCommRing (Scalar.restrictNorm hL)
      hL.isUltrametricDist_residueNormedCommRing hL.completeSpace_residueNormedCommRing _
      hB e he p _ _ _ _ _ _ _ hB e he j (fun _ ↦ rfl)
  · exact @transfer_iso K _ _ _ _ _ _ _ _ _ hB e he p _ _ _
      hL.residueNormedCommRing (Scalar.restrictNorm hL) hL.isUltrametricDist_residueNormedCommRing
      hL.completeSpace_residueNormedCommRing hB e he j (fun _ ↦ rfl)

set_option maxHeartbeats 1600000 in
include hA hf in
/-- The generic-field test can be read off from just a polynomial ideal
and substitution, even on an iterate image after finite scalar extension.
The additional hypothesis is checked at the first equality in the chain. -/
theorem polynomial_only_extension (m : ℕ) :
    letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
    letI : CompleteSpace L := FiniteDimensional.completeSpace K L
    letI := perfectoid_extension K L p
    letI : CharP 𝓀[L] p := Disc.residue_char p
    ∀ {n : ℕ} (π : ↥(Disc.Tate (Fin n) L) →ₐ[L] L ⊗[K] Q f m), Surjective π →
      ∀ (k : ℕ), 0 < k → ∀ t : Fin n → powerBoundedSubring (Disc.Tate (Fin n) L),
      (∀ i, (Scalar.extend L (next f m) ^ k) (π (Disc.coord (K := L) i)) = π (t i)) →
      ∀ J : Ideal (MvPolynomial (Fin n) 𝓀[L]),
      initialIdeal (K := L) (A := L ⊗[K] Q f m) (I := Fin n) π = J →
      let u := MvPolynomial.aeval (fun i ↦ Disc.red (t i))
      let C := pull u.toRingHom J
      (∃ l, C l = C (l+1)) ∧
      ∀ l, C l = C (l+1) → J.radical ≤ C l →
        (AffinoidLimit f.toRingHom p ↔ ∃ hu, polynomialCondition J u hu p) := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have : CompleteSpace L := FiniteDimensional.completeSpace K L
  have := perfectoid_extension K L p
  have : CharP 𝓀[L] p := Disc.residue_char p
  intro n π hπ k hk t ht J he
  have hL : IsAffinoidAlgebra L (L ⊗[K] Q f m) := isAffinoidAlgebra_tate.of_surjective π hπ
  let := hA.isClosed_ideal (equations f m)
  have := nontrivial f m
  have := (Scalar.injective (K := K) (A := Q f m) L).nontrivial
  let := hL.residueNormedCommRing
  let := hL.residueNormedAlgebra
  let := hL.isUltrametricDist_residueNormedCommRing
  let := hL.completeSpace_residueNormedCommRing
  have hi := (image_iff hA f m p).trans
    (scalar_iff (hA.quotient _) (next f m) (finite f m hf) p hL)
  have h := polynomial_only hL (Scalar.extend L (next f m))
    (Scalar.extend_finite L _ (finite f m hf)) p k hk π hπ t ht J he
  exact ⟨h.1,fun l hl hr ↦ hi.trans (h.2 l hl hr)⟩

end ScottishTwentyFive.Eventual.Formal
end
