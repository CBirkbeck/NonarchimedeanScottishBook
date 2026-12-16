module
public import LocalPerfectoid.Questions.Q20.LaurentPush

/-! # Laurent charts after extension of scalars in the module topology -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TensorProduct OpenTensor

set_option maxHeartbeats 1200000

variable {A : Type} (B : Type) [CommRing A] [CommRing B] [Algebra A B]
  {S : Type} [CommRing S] [TopologicalSpace S] [Algebra A S]
  [TopologicalSpace (S ⊗[A] B)] [IsModuleTopology S (S ⊗[A] B)]

section
variable [TopologicalSpace A] [TopologicalSpace B] [IsModuleTopology A B]
  [IsTopologicalRing (S ⊗[A] B)] {f : A}

theorem push_incl (hc : Continuous (algebraMap A S)) :
    Push (algebraMap A B) (algebraMap S (S ⊗[A] B)) (algebraMap A S) (incl A B S) := by
  refine ⟨continuous_algebraMap A B,continuous_algebraMap S _,?_,RingHom.ext (incl_scalar A B S),?_⟩
  · apply IsModuleTopology.continuous_of_ringHom (R := A)
    exact ((continuous_algebraMap S (S ⊗[A] B)).comp hc).congr
      (fun x ↦ (incl_scalar A B S x).symm)
  · intro R _ _ _ ρ σ _ hσ he
    exact tensor_lift ρ σ hσ he

variable [IsTopologicalRing S] [IsTateRing S]

theorem Inside.incl (h : Inside f (algebraMap A S)) :
    Inside (algebraMap A B f) (OpenTensor.incl A B S) :=
  h.push (push_incl B h.1)

theorem Exterior.incl (h : Exterior f (algebraMap A S)) :
    Exterior (algebraMap A B f) (OpenTensor.incl A B S) :=
  h.push (push_incl B h.1)

theorem Overlap.incl (h : Overlap f (algebraMap A S)) :
    Overlap (algebraMap A B f) (OpenTensor.incl A B S) :=
  h.push (push_incl B h.1)

end

section
variable {T : Type} [CommRing T] [TopologicalSpace T] [Algebra A T]
  [TopologicalSpace (T ⊗[A] B)] [IsModuleTopology T (T ⊗[A] B)]
  [IsTopologicalRing (T ⊗[A] B)] (φ : S →+* T)
  (hφ : ∀ a, φ (algebraMap A S a) = algebraMap A T a) {f : S}

/-- The global coefficient algebra `B` need not have a topology.
Only the module topologies over the two local bases enter. -/
theorem push_change (hc : Continuous φ) :
    Push (algebraMap S (S ⊗[A] B)) (algebraMap T (T ⊗[A] B)) φ (change A B φ hφ) := by
  refine ⟨continuous_algebraMap S _,continuous_algebraMap T _,?_,
    RingHom.ext (change_scalar A B φ hφ),?_⟩
  · apply IsModuleTopology.continuous_of_ringHom (R := S)
    exact ((continuous_algebraMap T (T ⊗[A] B)).comp hc).congr
      (fun x ↦ (change_scalar A B φ hφ x).symm)
  intro R _ _ _ ρ σ _ hσ he
  have hs (x : S) : ρ (algebraMap S (S ⊗[A] B) x) = σ (φ x) := DFunLike.congr_fun he x
  have he' : (ρ.comp (incl A B S)).comp (algebraMap A B) = σ.comp (algebraMap A T) := by
    ext x
    rw [RingHom.comp_apply,RingHom.comp_apply,incl_scalar,hs,hφ,RingHom.comp_apply]
  obtain ⟨k,⟨hk,hi,ht⟩,hu⟩ := tensor_lift _ _ hσ he'
  refine ⟨k,⟨hk,tensor_eq ?_ ?_,ht⟩,?_⟩
  · apply RingHom.ext
    intro b
    simp only [RingHom.comp_apply,change_incl]
    exact DFunLike.congr_fun hi b
  · apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply,change_scalar,hs]
    exact DFunLike.congr_fun ht (φ x)
  · rintro j ⟨hj,hj',ht'⟩
    apply hu j
    refine ⟨hj,?_,ht'⟩
    rw [←hj',RingHom.comp_assoc]
    exact congrArg j.comp (RingHom.ext (fun b ↦ (change_incl A B φ hφ b).symm))

variable [IsTopologicalRing T] [IsTateRing T]

theorem Inside.tensor (h : Inside f φ) :
    Inside (algebraMap S (S ⊗[A] B) f) (change A B φ hφ) :=
  h.push (push_change B φ hφ h.1)

theorem Exterior.tensor (h : Exterior f φ) :
    Exterior (algebraMap S (S ⊗[A] B) f) (change A B φ hφ) :=
  h.push (push_change B φ hφ h.1)

theorem Overlap.tensor (h : Overlap f φ) :
    Overlap (algebraMap S (S ⊗[A] B) f) (OpenTensor.change A B φ hφ) :=
  h.push (push_change B φ hφ h.1)

end
end ScottishTwenty.Shell
end
