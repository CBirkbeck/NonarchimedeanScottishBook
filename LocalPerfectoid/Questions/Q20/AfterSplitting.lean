module
public import LocalPerfectoid.Questions.Q20.SplitGenerated
public import LocalPerfectoid.Questions.Q20.SplitEmbedding
public import LocalPerfectoid.Questions.Q20.SplitList

/-! # Finite étale ascent after splitting a finite integral list -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function Polynomial Topology TensorProduct

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

/-- One finite list suffices for every perfectoid extension in which
the polynomials split. No flatness of the Tate rings is needed. -/
theorem after_splitting (p : ℕ) [Fact p.Prime] (A B : Type)
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B] [IsModuleTopology A B] :
    ∃ F : Finset (Polynomial (powerBoundedSubring A)), (∀ f ∈ F, f.Monic) ∧
      ∀ (S : Type) [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
      [IsTateRing S] [CompleteSpace S] [T2Space S] [Algebra A S] [IsPerfectoidTateRing p S],
      IsEmbedding (algebraMap A S) →
      (∀ f ∈ F, (f.map ((algebraMap A S).comp (powerBoundedSubring A).subtype)).Splits) →
      ∀ [UniformSpace (S ⊗[A] B)] [IsUniformAddGroup (S ⊗[A] B)] [IsTopologicalRing (S ⊗[A] B)]
      [IsModuleTopology S (S ⊗[A] B)] [CompleteSpace (S ⊗[A] B)] [T2Space (S ⊗[A] B)]
      [IsTateRing (S ⊗[A] B)],
      IsPerfectoidTateRing p (S ⊗[A] B) ∧
      IsEmbedding (Algebra.TensorProduct.includeRight : B →ₐ[A] S ⊗[A] B).toRingHom := by
  obtain ⟨F,hF,hs⟩ := split_list A B
  refine ⟨F,hF,?_⟩
  intro S _ _ _ _ _ _ _ _ _ hi hf _ _ _ _ _ _ _
  have : Module.Projective A B :=
    ((Content.etale_iff_projective_swan (A := A) (B := B) p).mp inferInstance).1
  obtain ⟨Y,hY,hg⟩ := hs S hf
  exact ⟨split_generated p Y hY hg,include_embedding hi⟩

end ScottishTwenty.Purity
end
