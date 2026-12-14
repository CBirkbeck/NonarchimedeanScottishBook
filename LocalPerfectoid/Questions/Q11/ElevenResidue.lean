module

public import LocalPerfectoid.Questions.Q11.ElevenCover

@[expose] public section

/-!
# Problem 11. Finite residue fields at the classical points

Over a complete field K with finite residue field, a function whose value at a
classical point x has absolute value one has a positive power congruent to one
at x. We use finiteness on canonical reductions for the finite extension κ(x)/K.
-/

open TauCeti TauCeti.Huber
open scoped NormedField Valued

namespace ScottishEleven

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Finite 𝓀[K]]

private theorem reduction_finite {B : Type*} [NormedCommRing B] [NormedAlgebra K B]
    [IsUltrametricDist B] [CompleteSpace B] (hB : IsAffinoidAlgebra K B)
    [Module.Finite K B] : Finite (CanonicalReduction B) := by
  have : Finite (CanonicalReduction K) :=
    Finite.of_injective _ (canonicalReductionRingEquivResidueField (K := K)).injective
  let f := (Algebra.ofId K B).reductionMap isAffinoidAlgebra_self hB
  let := f.toRingHom.toAlgebra
  have : Module.Finite (CanonicalReduction K) (CanonicalReduction B) :=
    (Algebra.ofId K B).finite_reductionMap isAffinoidAlgebra_self hB
      (fun b ↦ Algebra.IsIntegral.isIntegral (R := K) b)
  exact Module.finite_of_finite (CanonicalReduction K)

variable {A : Type*} [CommRing A] [Algebra K A]

/-- At a classical point, every function of absolute value one has torsion residue. -/
theorem torsion_at_point (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A)
    (z : A) (hz : pointNorm K x z = 1) :
    ∃ m : ℕ, pointNorm K x (z ^ (m+1) - 1) < 1 := by
  let B := A ⧸ x.asIdeal
  let hB := hA.quotient x.asIdeal
  let := hB.residueNormedCommRing
  let := hB.residueNormedAlgebra
  have := hB.isUltrametricDist_residueNormedCommRing
  have := hB.completeSpace_residueNormedCommRing
  have := hA.finite_quotient_of_isMaximal x.asIdeal
  have := reduction_finite hB
  let q : A →ₐ[K] B := Ideal.Quotient.mkₐ K x.asIdeal
  have hx (y : MaximalSpectrum B) : hB.maximalSpectrumComap q y = x := by
    symm
    apply MaximalSpectrum.ext
    refine x.isMaximal.eq_of_le (hB.maximalSpectrumComap q y).isMaximal.ne_top ?_
    rw [hB.maximalSpectrumComap_asIdeal]
    intro a ha
    change Ideal.Quotient.mk x.asIdeal a ∈ y.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact y.asIdeal.zero_mem
  have he (y : MaximalSpectrum B) (a : A) : pointNorm K y (q a) = pointNorm K x a := by
    rw [← hB.pointNorm_maximalSpectrumComap, hx y]
  let u : powerBoundedSubring B := ⟨q z, mem_powerBoundedSubring.mpr
    (hB.isPowerBounded_iff_forall_pointNorm_le_one.mpr fun y ↦ (he y z).le.trans hz.le)⟩
  let p (n : ℕ) : CanonicalReduction B := Ideal.Quotient.mk _ (u ^ n)
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite p
  obtain ⟨i,j,hij,heq⟩ : ∃ i j, i < j ∧ p j = p i := by
    rcases hij.lt_or_gt with h|h
    · exact ⟨i,j,h,heq.symm⟩
    exact ⟨j,i,h,heq⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_lt hij
  obtain ⟨y⟩ : Nonempty (MaximalSpectrum B) := inferInstance
  have hlt := hB.isTopologicallyNilpotent_iff_forall_pointNorm_lt_one.mp
    (mem_topologicallyNilpotentIdeal.mp (Ideal.Quotient.eq.mp heq)) y
  change pointNorm K y ((q z) ^ (i+m+1) - (q z) ^ i) < 1 at hlt
  rw [← map_pow, ← map_pow, ← map_sub, he, Nat.add_assoc, pow_add, ← mul_sub_one,
    hA.pointNorm_mul, x.pointNorm_pow, hz, one_pow, one_mul] at hlt
  exact ⟨m,hlt⟩

end ScottishEleven
