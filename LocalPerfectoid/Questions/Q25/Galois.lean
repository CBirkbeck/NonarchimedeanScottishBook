module

public import LocalPerfectoid.Questions.Q25.Criterion
public import LocalPerfectoid.Questions.Q25.FieldExtension
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A single presentation over a finite Galois extension suffices -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Perfectoid TensorProduct

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    (n : ℕ) {L : Type} [NontriviallyNormedField L] [NormedAlgebra K L]
    [FiniteDimensional K L] [IsGalois K L]

include hf in
/-- On the reduced image of a chosen iterate after a finite Galois
extension, assume only a Tate presentation surjective on integral
elements. Perfectoidness of the extension follows from the base field. -/
theorem bounded_test :
    letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
    letI : CompleteSpace L := FiniteDimensional.completeSpace K L
    ∀ {I : Type} [Fintype I] (π : ↥(Disc.Tate I L) →ₐ[L] L ⊗[K] Q f n), Surjective π →
      (∀ x : L ⊗[K] Q f n, supSeminorm L x ≤ 1 →
        ∃ y : ↥(Disc.Tate I L), ‖y‖ ≤ 1 ∧ π y = x) →
        (AffinoidLimit f.toRingHom p ↔ Condition hA f p) := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have : CompleteSpace L := FiniteDimensional.completeSpace K L
  have := perfectoid_extension K L p
  intro I _ π hπ hb
  have hL : IsAffinoidAlgebra L (L ⊗[K] Q f n) := by
    apply (isAffinoidAlgebra_tate (K := L) (σ := I)).of_surjective π
    exact hπ
  let := hL.residueNormedCommRing
  let := hL.residueNormedAlgebra
  let := hL.isUltrametricDist_residueNormedCommRing
  let := hL.completeSpace_residueNormedCommRing
  apply criterion_galois hA f hf p n hL π
  intro x
  obtain ⟨y, hy, hxy⟩ := hb x
    (hL.isPowerBounded_iff_supSeminorm_le_one.mp (Huber.mem_powerBoundedSubring.mp x.property))
  refine ⟨⟨y, Huber.mem_powerBoundedSubring.mpr
    (Huber.IsPowerBounded.of_norm_le_one hy)⟩, Subtype.ext ?_⟩
  rw [AlgHom.coe_powerBoundedMap]
  exact hxy

end ScottishTwentyFive.Eventual
end
