module

public import LocalPerfectoid.Questions.Q20.SwanGeneral
public import LocalPerfectoid.Questions.Q20.LaurentPush

/-! # Factoring a finite étale level through a perfectoid algebra -/

@[expose] public section
noncomputable section
namespace ScottishEighteen
open TauCeti TauCeti.Huber TauCeti.Perfectoid ScottishTwenty.Shell TensorProduct

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

variable (p : ℕ) [Fact p.Prime] {A B C D : Type}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
  [CommRing B] [TopologicalSpace B] [CommRing C] [TopologicalSpace C]
  [Algebra B C] [Module.Finite B C] [Algebra.Etale B C] [IsModuleTopology B C]
  [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]
  (s : B →+* A) (u : A →+* D) (v : C →+* D)
  (hs : Continuous s) (hu : Continuous u) (h : u.comp s = v.comp (algebraMap B C))

include hs hu h in
/-- A compatible square with a finite étale side factors continuously through
the base change of that side to the perfectoid vertex. -/
theorem etale_square :
    ∃ (E : Type) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsTateRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (_ : IsPerfectoidTateRing p E) (i : A →+* E) (j : C →+* E) (k : E →+* D),
      Continuous i ∧ Continuous j ∧ Continuous k ∧ i.comp s = j.comp (algebraMap B C) ∧
        k.comp i = u ∧ k.comp j = v := by
  let _ := s.toAlgebra
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let _ := finiteUniform A (A ⊗[B] C)
  obtain ⟨hg,hr,hm,ht,h₂,hc,_⟩ := finite_properties A (A ⊗[B] C)
  have he := ScottishTwenty.perfectoid_finite_etale p A (A ⊗[B] C)
  let i := algebraMap A (A ⊗[B] C)
  let j := OpenTensor.incl B C A
  have hi : Continuous i := continuous_algebraMap _ _
  have heq : i.comp s = j.comp (algebraMap B C) :=
    RingHom.ext fun a ↦ (OpenTensor.incl_scalar B C A a).symm
  have hj : Continuous j := IsModuleTopology.continuous_of_ringHom (R := B) j
    (heq ▸ (show Continuous (i.comp s) from hi.comp hs))
  obtain ⟨k,⟨hk,hj',hi'⟩,_⟩ :=
    tensor_lift (A := B) (S := A) v u hu h.symm
  exact ⟨A ⊗[B] C,_,_,hg,hr,ht,hc,h₂,he,i,j,k,hi,hj,hk,heq,hi',hj'⟩

end ScottishEighteen
end
