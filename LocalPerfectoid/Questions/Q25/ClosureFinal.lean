module

public import LocalPerfectoid.Questions.Q25.ClosureField
public import LocalPerfectoid.Questions.Q25.ClosureReduced

/-! # Tests on the reduced affinoid over the completed algebraic closure -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] {n : ℕ} (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A) (hπ : Surjective π)
    (f : A →ₐ[K] A) (hf : f.Finite) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

local notation "ℭ" => CompletedAlgClosure K
local notation "U" => Disc.Tate (Fin n) ℭ

/-- Base change of the presentation to the completed algebraic closure. -/
abbrev Relations : Ideal U := Ideal.map (change ℭ n) (RingHom.ker π.toRingHom)

abbrev Base := U ⧸ Relations π

/-- The reduced geometric affinoid. -/
abbrev Y := Base π ⧸ nilradical (Base π)

omit [IsUltrametricDist A] [CompleteSpace A] [Nontrivial A] in
theorem y_affinoid : IsAffinoidAlgebra ℭ (Y π) :=
  (isAffinoidAlgebra_tate.quotient (Relations π)).quotient _

omit [IsUltrametricDist A] [CompleteSpace A] [Nontrivial A] in
theorem y_reduced : IsReduced (Y π) := by
  constructor
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨m,hm⟩ := hx
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at hm
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
  obtain ⟨d,hd⟩ := hm
  exact ⟨m*d,by rw [pow_mul,hd]⟩

include hπ hf in
set_option maxHeartbeats 1400000 in
/-- For any strict presentation the two criteria transfer to the same
endomorphism on the reduced geometric fibre. They differ only by the
uniformity of the error bound. -/
theorem closure_reduction : Nontrivial (Y π) ∧
    ∃ g : Y π →ₐ[ℭ] Y π,
      (AffinoidLimit f.toRingHom p ↔ ∃ δ : ℝ, δ < 1 ∧ Approx (K := ℭ) (A := Y π) g p (· ≤ δ)) ∧
      (Condition ((isAffinoidAlgebra_iff _ _).mpr ⟨n,π,hπ⟩) f p ↔ Approx (K := ℭ) (A := Y π) g p (· < 1)) := by
  have hA : IsAffinoidAlgebra K A := (isAffinoidAlgebra_iff _ _).mpr ⟨n,π,hπ⟩
  let hB : IsAffinoidAlgebra ℭ (Base π) := isAffinoidAlgebra_tate.quotient _
  let := hB.residueNormedCommRing
  let := hB.residueNormedAlgebra
  let := hB.isUltrametricDist_residueNormedCommRing
  let := hB.completeSpace_residueNormedCommRing
  let := NormedAlgebra.restrictScalars K ℭ (Base π)
  have : IsScalarTower K ℭ (Base π) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let τ := Ideal.Quotient.mkₐ ℭ (Relations π)
  obtain ⟨q,u,hd,hc,he,hq⟩ := presented_data (C := ℭ) (B := Base π) π hπ τ (Ideal.Quotient.mkₐ_surjective ℭ (Relations π))
    (Ideal.Quotient.mkₐ_ker ℭ (Relations π)) (dense_alg K) f
  exact reduced_comparison u hA hB f hf p q hd hc he hq

end ScottishTwentyFive.Eventual.Geometric
end
