module

public import LocalPerfectoid.Questions.Q25.ScalarCriterion

/-! # Testing the original canonical reduction using a distinguished extension

One may pass first to the reduced image of any iterate, in particular to
the reduced eventual image. The actual bounded test still uses only the
original canonical reduction. -/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    (n : ℕ)

local notation "J" => equations f n

include hf in
theorem of_image :
    letI := hA.isClosed_ideal J
    letI := nontrivial f n
    (Condition (hA.quotient J) (next f n) p → AffinoidLimit (next f n).toRingHom p) →
      (AffinoidLimit f.toRingHom p ↔ Condition hA f p) := by
  let := hA.isClosed_ideal J
  have := nontrivial f n
  intro h
  refine ⟨necessary hA f p hf, fun H ↦ (image_iff hA f n p).mpr (h ?_)⟩
  exact condition_ascent hA (hA.quotient J) (hA.quotient J) f (next f n)
    (Ideal.Quotient.mkₐ K J) p (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
    (fun _ ↦ rfl) H

include hf in
/-- Distinguished presentation on a reduced image over the original field. -/
theorem criterion_image :
    letI := hA.isClosed_ideal J
    ∀ {I : Type} [Fintype I] (π : ↥(Disc.Tate I K) →ₐ[K] Q f n),
      Surjective (π.powerBoundedMap (isAffinoidAlgebra_tate (K := K) (σ := I)) (hA.quotient J)) →
        (AffinoidLimit f.toRingHom p ↔ Condition hA f p) := by
  let := hA.isClosed_ideal J
  have := nontrivial f n
  intro I _ π hπ
  exact of_image hA f hf p n
    (affinoid_iff (hA.quotient J) (next f n) p (finite f n hf) π hπ).mpr

variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]
    [IsPerfectoidField p L]

set_option maxHeartbeats 1200000 in
include hf in
/-- A presentation is only needed on a reduced iterate image after finite
Galois extension. It plays no role in the statement of the test itself. -/
theorem criterion_galois (hL : IsAffinoidAlgebra L (L ⊗[K] Q f n)) :
    letI := hL.residueNormedCommRing
    letI := hL.residueNormedAlgebra
    letI := hL.isUltrametricDist_residueNormedCommRing
    letI := hL.completeSpace_residueNormedCommRing
    ∀ {I : Type} [Fintype I] (π : ↥(Disc.Tate I L) →ₐ[L] L ⊗[K] Q f n),
      Surjective (π.powerBoundedMap (isAffinoidAlgebra_tate (K := L) (σ := I)) hL) →
        (AffinoidLimit f.toRingHom p ↔ Condition hA f p) := by
  let := hA.isClosed_ideal J
  have := nontrivial f n
  intro I _ π hπ
  exact of_image hA f hf p n
    (Scalar.criterion (hA.quotient J) (next f n) (finite f n hf) hL p π hπ).1.mpr

end ScottishTwentyFive.Eventual
end
