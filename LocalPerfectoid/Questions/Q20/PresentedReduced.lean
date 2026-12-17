module
public import LocalPerfectoid.Questions.Q20.PresentedTopology
public import LocalPerfectoid.Questions.Q20.HausdorffCriterion
public import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete

/-! # Automatic separatedness of reduced finite algebras of finite presentation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity
set_option maxHeartbeats 1400000

variable (A B : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Module.FinitePresentation A B]

variable (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]

include p in
/-- Automatic unramifiedness for a finite Swan algebra of finite presentation. -/
theorem fp_unramified (hs : SwanSeminormal B) : Algebra.FormallyUnramified A B := by
  have := reduced_of_swan hs
  let := moduleTopology A B
  have : IsModuleTopology A B := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A B
  let := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  have : IsTateRing B := IsTateRing.of_isModuleTopology (A := A)
  obtain ⟨_,_⟩ := (isNaturallyComplete_iff (A := A) (M := B)).mp (naturally_complete A B)
  exact unramified_of_swan p A B hs

include A in
theorem fp_completion [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [IsModuleTopology A B] (hs : SwanSeminormal B) :
    IsPerfectoidTateRing p (Completion B) :=
  (swan_completion_iff p A B hs).mpr (fp_unramified A B p hs)

end ScottishTwenty.Ordinary
end
