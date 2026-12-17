module
public import LocalPerfectoid.Questions.Q20.ConductorGeneral
public import LocalPerfectoid.Questions.Q20.FreeCover
public import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete

/-! # Automatic separatedness of reduced finite algebras of finite presentation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber UniformSpace
open scoped Uniformity
set_option maxHeartbeats 1400000

variable (A B : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Module.FinitePresentation A B]

/-- The module topology is complete and Hausdorff on a reduced finite
algebra of finite presentation over any complete Hausdorff Tate ring. -/
theorem naturally_complete [IsReduced B] : IsNaturallyComplete A B := by
  obtain ⟨D,_,_,_,_,f,hf,hk⟩ := free_cover_fg A B
  let : TopologicalSpace D := moduleTopology A D
  have : IsModuleTopology A D := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A D
  let := IsTopologicalAddGroup.rightUniformSpace D
  have : IsUniformAddGroup D := isUniformAddGroup_of_addCommGroup
  have : IsTateRing D := IsTateRing.of_isModuleTopology (A := A)
  have : T2Space D := t2Space_moduleTopology_of_projective
  have : CompleteSpace D := completeSpace_moduleTopology (A := A) (M := D)
  apply (isNaturallyComplete_iff_isClosed_ker (q := f.toLinearMap) hf).mpr
  exact closed_of_fg_radical (RingHom.ker f.toRingHom) hk
    ((RingHom.ker_isRadical_iff_reduced_of_surjective hf).mpr inferInstance)

end ScottishTwenty.Ordinary
end
