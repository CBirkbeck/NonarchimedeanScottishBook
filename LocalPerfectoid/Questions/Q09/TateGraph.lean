module

public import LocalPerfectoid.Questions.Q09.GraphSteps
public import LocalPerfectoid.Questions.Q09.GraphTransport
public import LocalPerfectoid.Questions.Q09.GlobalSteps

/-! # Simultaneous finite étale graph theorem over Tate rings -/

@[expose] public section
noncomputable section
namespace ScottishNine.Analytic
open TauCeti TauCeti.Huber Topology Filter Laurent Branch TensorProduct

set_option maxHeartbeats 1400000 in
/-- One invertible base numerator suffices. No condition on the
denominator or the remaining numerators is needed. -/
theorem tate_graph (A R : Type) [CommRing A] [CommRing R]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
    [CompleteSpace R] [T2Space R] [Algebra A R] [Module.Finite A R] [Algebra.Etale A R]
    [IsModuleTopology A R] {n : ℕ} (g : R) (f : Fin n → R) (q : A)
    (hq : IsUnit q) (h : algebraMap A R q ∈ Set.range f) :
    graph_good g f ∧ Syzygy (equations g f) := by
  obtain ⟨i,hi⟩ := h
  cases n
  · exact Fin.elim0 i
  rename_i n
  rcases subsingleton_or_nontrivial R with hR|hR
  · have : Subsingleton (Series (n+1) R) :=
      ⟨fun x y => Laurent.ext fun _ => Subsingleton.elim _ _⟩
    have : Subsingleton (relQuot (equations g f)) :=
      Function.Surjective.subsingleton (Ideal.Quotient.mk_surjective)
    refine ⟨⟨?_, isUniform_iff.mpr ((isBounded_singleton 0).subset fun a _ ↦
      Set.mem_singleton_iff.mpr (Subsingleton.elim a 0))⟩, ?_⟩
    · exact isClosed_discrete _
    · intro c _
      exact ⟨0,fun i => Subsingleton.elim _ _⟩
  have : Nontrivial A := (algebraMap A R).domain_nontrivial
  let := moduleTopology A (A ⊗[A] R)
  have : IsModuleTopology A (A ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A (A ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (A ⊗[A] R)
  have : IsUniformAddGroup (A ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (A ⊗[A] R) := IsTateRing.of_isModuleTopology (A := A)
  obtain ⟨_, _⟩ := Laurent.complete_tensor (A := A) (D := A) R
  let e := Algebra.TensorProduct.lid A R
  have hm : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hn : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hs : Steps g (f i :: List.ofFn (f ∘ i.succAbove)) (rightIn A R A) := by
    rw [hi]
    exact global_steps hq _ _
  obtain ⟨hu,hz⟩ := simultaneous _ _ _ _ hs
  exact ⟨transport e.symm.toRingEquiv hn hm g f hu,
    transport_syzygy e.symm.toRingEquiv hn hm g f hz⟩

end ScottishNine.Analytic
end
