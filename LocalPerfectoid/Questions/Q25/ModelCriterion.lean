module
public import LocalPerfectoid.Questions.Q25.ModelPowers
public import LocalPerfectoid.Questions.Q25.ModelCone
public import LocalPerfectoid.Questions.Q25.LocalCriterion

/-! # Global density on the specified affinoid dynamical limit -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] [IsTateRing A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    (S : Pair B) (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
variable (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)

variable (hv : ∀ n a, v (n + 1) (f a) = v n a)
    (e : spa S.plus ≃ₜ Isometric.compatible f.toRingHom)
    (he : ∀ y i, ((e y).val i).val = ValuationSpectrum.comap (v i) y.val)

include hA hf hv he in
/-- On the given uniform affinoid model, perfectoidness is equivalent to
the finite-stage reduction criterion. No separate assumption on global
density is needed. -/
theorem perfectoid_iff [IsUniform B] (hl : LocallyApproximable S hs Q hQ P v hc hp) :
    IsPerfectoidTateRing p B ↔ Condition hA f p := by
  refine ⟨fun _ ↦ (path_iff hA f hf p).mp
    (path_powers S hs Q hQ P v hc hp f.toRingHom hv e he p hl),
    fun h ↦ ?_⟩
  exact (of_affinoid S hs Q hQ P v hc hp f.toRingHom hv e he p
    ((Stable.affinoid_iff p hA f hf).mpr h) hl).1

include hA hf hv he in
/-- For a perfectoid affinoid model of this tower, local approximation
of scalar restrictions is equivalent to joint density of the original
stage maps on that very same ring. -/
theorem local_iff_dense [IsPerfectoidTateRing p B] :
    LocallyApproximable S hs Q hQ P v hc hp ↔ Dense (⋃ i, Set.range (v i)) := by
  refine ⟨fun hl ↦ ?_, locallyApproximable_of_dense S hs Q hQ P v hc hp⟩
  have := IsPerfectoidTateRing.isUniform p (R := B)
  have h := (perfectoid_iff hA f hf p S hs Q hQ P v hc hp hv e he hl).mp inferInstance
  exact (of_affinoid S hs Q hQ P v hc hp f.toRingHom hv e he p
    ((Stable.affinoid_iff p hA f hf).mpr h) hl).2

end ScottishTwentyFive.Eventual.Model
end
