module

public import LocalPerfectoid.Questions.Q25.IntegralAscent

/-! # The bounded test under an integral extension of strict affinoids

The coefficient field of the target may be larger than the source field.
The integral comparison only uses that the target is also an affinoid
algebra over the source field.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K L A B : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedCommRing B] [NormedAlgebra K B] [NormedAlgebra L B]
    [IsUltrametricDist B] [CompleteSpace B]
    [Nontrivial A] [Nontrivial B] (hA : IsAffinoidAlgebra K A)
    (hB : IsAffinoidAlgebra K B) (hL : IsAffinoidAlgebra L B)
    (f : A →ₐ[K] A) (g : B →ₐ[L] B) (q : A →ₐ[K] B)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K] [IsPerfectoidField p L]

include hB in
/-- The target reduction is integral over the source reduction. The
integral ascent argument applies without any restriction on ramification. -/
theorem condition_ascent (hq : q.toRingHom.IsIntegral)
    (hc : ∀ a, q (f a) = g (q a)) (H : Condition hA f p) :
    Condition hL g p := by
  have := Affinoid.reduction_nontrivial hL
  have := hL.isNagata_canonicalReduction
  have := Affinoid.reduction_char hL p
  rw [condition_iff] at H ⊢
  refine integral_ascent _ _ _ ?_ p (q.isIntegral_reductionMap hA hB hq) H
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.reductionMap_mk]
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  simp only [AlgHom.coe_powerBoundedMap, hc]

include hA hB in
/-- A distinguished presentation may be used solely on the larger ring. -/
theorem ascent (hf : f.Finite) (hg : g.Finite)
    (hq : q.toRingHom.IsIntegral) (hc : ∀ a, q (f a) = g (q a))
    {I : Type} [Fintype I] (π : ↥(Disc.Tate I L) →ₐ[L] B)
    (hπ : Surjective (π.powerBoundedMap (isAffinoidAlgebra_tate (K := L) (σ := I)) hL))
    (H : AffinoidLimit f.toRingHom p) : AffinoidLimit g.toRingHom p :=
  (affinoid_iff hL g p hg π hπ).mpr
    (condition_ascent hA hB hL f g q p hq hc (necessary hA f p hf H))

end ScottishTwentyFive.Eventual
end
