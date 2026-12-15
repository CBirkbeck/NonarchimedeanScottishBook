module
public import LocalPerfectoid.Questions.Q09.TensorSteps

/-! # Descent along finite projective extensions

The proof of graph descent through Laurent cuts only needs projectivity.
Use the projective dual-basis argument from Problem 9 and completeness of
a finite projective module, even when the algebra is ramified.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open TauCeti TauCeti.Huber Topology TensorProduct ScottishNine.Laurent ScottishNine.Branch

variable {A D B C E : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C] [CommRing E]
    (R : Type) [CommRing R] [Algebra A R] [Module.Finite A R] [Module.Projective A R]
    [UniformSpace D] [IsTopologicalRing D] [IsUniformAddGroup D] [CompleteSpace D]
    [IsTateRing D] [T0Space D]

theorem complete_projective [Algebra A D] [UniformSpace (D ⊗[A] R)]
    [IsUniformAddGroup (D ⊗[A] R)] [IsModuleTopology D (D ⊗[A] R)] :
    CompleteSpace (D ⊗[A] R) ∧ T2Space (D ⊗[A] R) :=
  (isNaturallyComplete_iff (A := D) (M := D ⊗[A] R)).mp IsNaturallyComplete.of_projective

variable {R}
variable [UniformSpace B] [UniformSpace C] [UniformSpace E]
    [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing E]
    [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup E]
    [CompleteSpace B] [CompleteSpace C] [CompleteSpace E]
    [IsTateRing B] [IsTateRing C] [IsTateRing E]
    [T0Space B] [T0Space C] [T0Space E]

omit [Module.Projective A R] [Module.Finite A R]
  [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsTateRing D]
  [CompleteSpace D] [T0Space D] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T0Space B] in
theorem right_bc [Algebra A D] [Algebra A B] (l : D →ₐ[A] B) :
    (bc R l).comp (rightIn A R D) = rightIn A R B := by
  apply RingHom.ext
  intro x
  change bc R l ((1 : D) ⊗ₜ[A] x) = (1 : B) ⊗ₜ[A] x
  rw [bc_tmul,map_one]

set_option maxHeartbeats 2000000 in
theorem descend (σ : A →+* D) (g : R) (fs : List R)
    {l : D →+* B} {r : D →+* C} {p : B →+* E} {q : C →+* E}
    (H : StrictCut l r p q)
    (hB : BaseSteps (l.comp σ) g fs) (hC : BaseSteps (r.comp σ) g fs)
    (hE : BaseSteps (p.comp (l.comp σ)) g fs) : BaseSteps σ g fs := by
  let := σ.toAlgebra
  let := (l.comp σ).toAlgebra
  let := (r.comp σ).toAlgebra
  let := (p.comp (l.comp σ)).toAlgebra
  let L : D →ₐ[A] B := { l with commutes' := fun _ ↦ rfl }
  let S : D →ₐ[A] C := { r with commutes' := fun _ ↦ rfl }
  let P : B →ₐ[A] E := { p with commutes' := fun _ ↦ rfl }
  let Q : C →ₐ[A] E := { q with commutes' := fun a ↦ (H.comm (σ a)).symm }
  let := moduleTopology D (D ⊗[A] R)
  let := moduleTopology B (B ⊗[A] R)
  let := moduleTopology C (C ⊗[A] R)
  let := moduleTopology E (E ⊗[A] R)
  have : IsModuleTopology D (D ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing D (D ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (D ⊗[A] R)
  have : IsUniformAddGroup (D ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (D ⊗[A] R) := IsTateRing.of_isModuleTopology (A := D)
  obtain ⟨_, _⟩ := complete_projective (A := A) (D := D) R
  have : IsModuleTopology B (B ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing B (B ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (B ⊗[A] R)
  have : IsUniformAddGroup (B ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (B ⊗[A] R) := IsTateRing.of_isModuleTopology (A := B)
  obtain ⟨_, _⟩ := complete_projective (A := A) (D := B) R
  have : IsModuleTopology C (C ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing C (C ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (C ⊗[A] R)
  have : IsUniformAddGroup (C ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (C ⊗[A] R) := IsTateRing.of_isModuleTopology (A := C)
  obtain ⟨_, _⟩ := complete_projective (A := A) (D := C) R
  have : IsModuleTopology E (E ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing E (E ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (E ⊗[A] R)
  have : IsUniformAddGroup (E ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (E ⊗[A] R) := IsTateRing.of_isModuleTopology (A := E)
  obtain ⟨_, _⟩ := complete_projective (A := A) (D := E) R
  have ht : StrictCut (bc R L) (bc R S) (bc R P) (bc R Q) :=
    strict_of_complete (tensor_cut (l := L) (r := S) (p := P) (q := Q) R H.toCut)
      (continuous_bc R H.cl) (continuous_bc R H.cr)
      (continuous_bc R H.cp) (continuous_bc R H.cq)
  exact Steps.descend g fs ht (rightIn A R D) (rightIn A R B) (rightIn A R C) (rightIn A R E)
    (right_bc L) (right_bc S) (right_bc P) (right_bc Q) hB hC hE


end ScottishTwentyOne.TameRoot
end
