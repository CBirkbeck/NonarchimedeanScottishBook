module

public import LocalPerfectoid.Questions.Q25.ClosureFinal

/-! # One geometric presentation suffices for the test over the original field -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

section Uniform

variable {C B : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [CommRing B] [Algebra C B] [Nontrivial B] (hB : IsAffinoidAlgebra C B)
    (g : B →ₐ[C] B) (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p C]

include hB in
theorem uniform_of_presentation {I : Type} [Fintype I] (π : ↥(Disc.Tate I C) →ₐ[C] B)
    (hπ : ∀ b, supSeminorm C b ≤ 1 →
      ∃ t, supSeminorm C t ≤ 1 ∧ π t = b) (H : Approx g p (· < 1)) :
    ∃ δ : ℝ, δ < 1 ∧ Approx g p (· ≤ δ) := by
  let := hB.residueNormedCommRing
  let := hB.residueNormedAlgebra
  let := hB.isUltrametricDist_residueNormedCommRing
  let := hB.completeSpace_residueNormedCommRing
  let hT : IsAffinoidAlgebra C (Disc.Tate I C) := isAffinoidAlgebra_tate
  have ht : Surjective (π.powerBoundedMap hT hB) := by
    intro b
    obtain ⟨t, ht, he⟩ := hπ b
      (hB.isPowerBounded_iff_supSeminorm_le_one.mp (mem_powerBoundedSubring.mp b.property))
    exact ⟨⟨t, mem_powerBoundedSubring.mpr
      (hT.isPowerBounded_iff_supSeminorm_le_one.mpr ht)⟩,
      Subtype.ext ((π.coe_powerBoundedMap hT hB _).trans he)⟩
  obtain ⟨w, hw, _, _, n, hn⟩ := simultaneous hB g p π ht ((test_approx hB g p).mpr H)
  refine ⟨supSeminorm C ((w : B) ^ p),
    hB.isTopologicallyNilpotent_iff_supSeminorm_lt_one.mp
      (hw.isTopologicallyNilpotent.pow hp.out.ne_zero), ?_⟩
  intro x hx
  let X : powerBoundedSubring B := ⟨x, mem_powerBoundedSubring.mpr
    (hB.isPowerBounded_iff_supSeminorm_le_one.mpr hx)⟩
  obtain ⟨y, u, hu⟩ := hn X
  refine ⟨n, y, ?_⟩
  have heq := congrArg Subtype.val hu
  change ((g.powerBoundedMap hB hB ^ n) X : B) - (↑(y ^ p) : B) = (↑(w ^ p) : B) * u at heq
  rw [pb_pow, Subring.coe_pow, Subring.coe_pow] at heq
  change supSeminorm C ((g.toRingHom ^ n) (X : B) - (y : B) ^ p) ≤ _
  rw [heq]
  exact (hB.supSeminorm_mul_le _ _).trans (mul_le_of_le_one_right (supSeminorm_nonneg _)
    (hB.isPowerBounded_iff_supSeminorm_le_one.mp (mem_powerBoundedSubring.mp u.property)))

end Uniform

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] {n : ℕ} (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A) (hπ : Surjective π)
    (f : A →ₐ[K] A) (hf : f.Finite) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

local notation "ℭ" => CompletedAlgClosure K

include hπ hf in
/-- Only the reduced quotient over the completed algebraic closure
needs a distinguished presentation. No extension of finite degree,
reducedness over the ground field or injectivity of the transition map
is assumed. -/
theorem closure_test {I : Type} [Fintype I] (v : ↥(Disc.Tate I ℭ) →ₐ[ℭ] Y π)
    (hv : ∀ b : Y π, supSeminorm ℭ b ≤ 1 →
      ∃ t : Disc.Tate I ℭ, supSeminorm ℭ t ≤ 1 ∧ v t = b) :
    AffinoidLimit f.toRingHom p ↔ Condition ((isAffinoidAlgebra_iff _ _).mpr ⟨n, π, hπ⟩) f p := by
  have := closed_perfectoid K p
  obtain ⟨hY, u, hu, hc⟩ := closure_reduction π hπ f hf p
  refine ⟨necessary _ f p hf, fun H ↦ hu.mpr ?_⟩
  exact uniform_of_presentation (C := ℭ) (B := Y π) (y_affinoid π) u p v hv (hc.mp H)

end ScottishTwentyFive.Eventual.Geometric
end
