module
public import LocalPerfectoid.Questions.Q20.FibreRoots
public import LocalPerfectoid.Questions.Q20.EtaleLattice

/-! # Reflection of the finite projective module topology by scalar extension -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function Polynomial Topology TensorProduct

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {A B S : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Projective A B]
    [TopologicalSpace B] [IsTopologicalRing B] [IsModuleTopology A B]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [Algebra A S]
    [TopologicalSpace (S ⊗[A] B)] [IsTopologicalRing (S ⊗[A] B)]
    [IsModuleTopology S (S ⊗[A] B)]

/-- The finite-projective pullback has the subspace topology, including for
a base map which is neither flat nor a finite extension. -/
theorem include_embedding (h : IsEmbedding (algebraMap A S)) :
    IsEmbedding (Algebra.TensorProduct.includeRight : B →ₐ[A] S ⊗[A] B).toRingHom := by
  let j := (Algebra.TensorProduct.includeRight : B →ₐ[A] S ⊗[A] B)
  have hj : Continuous j.toRingHom := by
    apply IsModuleTopology.continuous_of_ringHom (R := A)
    rw [←Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
    exact (continuous_algebraMap S (S ⊗[A] B)).comp h.continuous
  obtain ⟨n,e,l,he⟩ := Content.dual (A := A) (B := B)
  let t : B →ₗ[A] (Fin n → A) := LinearMap.pi l
  let s : (Fin n → A) →ₗ[A] B :=
    ∑ i, (LinearMap.proj i : (Fin n → A) →ₗ[A] A).smulRight (e i)
  have hs : LeftInverse s t := by
    intro b
    dsimp [s]
    rw [LinearMap.sum_apply]
    exact he b
  have ht := hs.isEmbedding (IsModuleTopology.continuous_of_linearMap s)
    (IsModuleTopology.continuous_of_linearMap t)
  let q : S ⊗[A] B →ₗ[S] (Fin n → S) := LinearMap.pi (fun i ↦ Content.liftCoeff S (l i))
  apply IsEmbedding.of_comp hj (IsModuleTopology.continuous_of_linearMap q)
  have eq : q ∘ j.toRingHom = Pi.map (fun _ : Fin n ↦ (algebraMap A S : A → S)) ∘ t := by
    funext b i
    change Content.liftCoeff S (l i) ((1:S) ⊗ₜ[A] b) = algebraMap A S (l i b)
    rw [Content.liftCoeff,LinearMap.liftBaseChange_tmul,one_smul]
    rfl
  rw [eq]
  exact (IsEmbedding.piMap (fun _ ↦ h)).comp ht

end ScottishTwenty.Purity
end
