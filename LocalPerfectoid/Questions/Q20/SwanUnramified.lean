module
public import LocalPerfectoid.Questions.Q20.UnramifiedCriterion
public import LocalPerfectoid.Questions.Q20.AICUnramified
public import LocalPerfectoid.Questions.Q20.AICDescent
public import LocalPerfectoid.Questions.Q20.NoCollision

/-! # Finite Swan algebras over absolutely integrally closed rings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity
set_option maxHeartbeats 1600000

section

variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    [IsAbsolutelyIntegrallyClosed A]

/-- A local finite Swan algebra over an absolutely integrally closed
ring is a quotient of the base. No topology is involved. -/
theorem local_surjective [IsLocalRing B] (hs : SwanSeminormal B) :
    Surjective (algebraMap A B) :=
  subintegral_surjective A B hs fun _ _ _ f g he ↦ no_collision hs f g he

include A in
/-- A finite Swan algebra over an absolutely integrally closed ring
is unramified, with no finite presentation hypothesis. -/
theorem swan_unramified (hs : SwanSeminormal B) : Algebra.FormallyUnramified A B :=
  aic_unramified_of_local (fun R S _ _ _ _ _ _ _ ↦ local_surjective R S) hs

end

variable (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] (B : Type) [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [Algebra A B] [Module.Finite A B] [IsModuleTopology A B]

include A in
/-- In particular the ordinary completion is perfectoid over an
absolutely integrally closed perfectoid Tate base, without separatedness. -/
theorem aic_completion [IsAbsolutelyIntegrallyClosed A] (hs : SwanSeminormal B) :
    IsPerfectoidTateRing p (Completion B) :=
  (swan_completion_iff p A B hs).mpr (swan_unramified A B hs)

end ScottishTwenty.Ordinary
end
