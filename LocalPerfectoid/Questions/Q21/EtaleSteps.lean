module
public import LocalPerfectoid.Questions.Q09.GlobalSteps

/-! # Strict graph equations away from ramification

Reinterpret the finite étale result of Problem 9 on the finite algebra
itself by descending through the base-change isomorphism.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open TauCeti TauCeti.Huber Topology TensorProduct ScottishNine.Laurent ScottishNine.Branch
open ScottishThirty.Patching

variable {D R : Type} [CommRing D] [CommRing R]
    [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
    [IsTateRing D] [CompleteSpace D] [T2Space D]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] [T2Space R]

omit [T2Space R] in
theorem steps_of_bijective (φ : R →+* D) (hc : Continuous φ) (hb : Function.Bijective φ)
    (g : R) (fs : List R) (h : Steps g fs φ) : Steps g fs (RingHom.id R) := by
  have cut : Cut φ φ (RingHom.id D) (RingHom.id D) := by
    refine ⟨fun _ ↦ rfl, fun _ _ h _ ↦ hb.1 h, ?_, fun d ↦ ⟨d,0,sub_zero d⟩⟩
    intro b c eq
    obtain ⟨x,hx⟩ := hb.2 b
    exact ⟨x,hx,hx.trans eq⟩
  have H := strict_of_complete cut hc hc continuous_id continuous_id
  exact Steps.descend g fs H (RingHom.id R) φ φ φ rfl rfl rfl rfl h h h

set_option maxHeartbeats 1000000 in
theorem etale_steps [Algebra D R] [Module.Finite D R] [Algebra.Etale D R]
    [IsStablyUniform D] [IsModuleTopology D R] {q : D} (hq : IsUnit q)
    (g : R) (fs : List R) :
    Steps g (algebraMap D R q :: fs) (RingHom.id R) := by
  rcases subsingleton_or_nontrivial R with h|h
  · have : IsUniform D := IsStablyUniform.isUniform
    have : IsUniform R := IsUniform.of_isModuleTopology_of_etale (A := D)
    have h0 : ∀ a : R, IsPowerBounded a :=
      fun a ↦ (Subsingleton.elim (0 : R) a) ▸ (IsPowerBounded.of_isTopologicallyNilpotent .zero)
    have hu : ∀ a : R, IsUnit a := fun a ↦ (Subsingleton.elim (1 : R) a) ▸ isUnit_one
    have hs : Simple (0 : R) := ⟨0,0,fun _ ↦ h0 _,Subsingleton.elim _ _,
      Subsingleton.elim _ _,hu _⟩
    exact graph_steps g _ fs (RingHom.id R) 0 0 .zero (hu _) (h0 _)
      ⟨0,Subsingleton.elim _ _,hs⟩ (fun _ _ ↦ ⟨0,Subsingleton.elim _ _,hs⟩)
  have : Nontrivial D := (algebraMap D R).domain_nontrivial
  let := moduleTopology D (D ⊗[D] R)
  have : IsModuleTopology D (D ⊗[D] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing D (D ⊗[D] R)
  let := IsTopologicalAddGroup.rightUniformSpace (D ⊗[D] R)
  have : IsUniformAddGroup (D ⊗[D] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (D ⊗[D] R) := IsTateRing.of_isModuleTopology (A := D)
  obtain ⟨_,_⟩ := complete_tensor (A := D) (D := D) R
  let e := Algebra.TensorProduct.lid D R
  have hc : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  exact steps_of_bijective (rightIn D R D) hc e.symm.bijective g _ (global_steps hq g fs)

end ScottishTwentyOne.TameRoot
end
