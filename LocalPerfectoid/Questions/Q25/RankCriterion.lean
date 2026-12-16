module

public import LocalPerfectoid.Questions.Q25.RankGeneral
public import LocalPerfectoid.Questions.Q25.ClosureTest

/-! # The general strict affinoid criterion from ranks over the geometric field -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open Geometric

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A)
    (f : A →ₐ[K] A) (hf : f.Finite) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

set_option maxHeartbeats 350000 in
include hf in
/-- A statement only about the generic ranks of finite maps of domains
over the completed algebraic closure suffices for all finite endomorphisms,
including on nonreduced algebras. -/
theorem criterion_of_ranks (H : Ranks (CompletedAlgClosure K)) :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  obtain ⟨n,π,hπ⟩ := (isAffinoidAlgebra_iff K A).mp hA
  have := (closure_reduction π hπ f hf p).1
  have := y_reduced π
  obtain ⟨I,hI,v,hv⟩ := integral_lifts (y_affinoid π) H
  exact closure_test π hπ f hf p v hv

end ScottishTwentyFive.Eventual.Stable
end
