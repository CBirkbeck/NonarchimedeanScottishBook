module

public import LocalPerfectoid.Questions.Q09.EtaleCut
public import LocalPerfectoid.Questions.Q09.DescendSteps

/-! # Graph steps after arbitrary restrictions of the base -/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch
open TauCeti TauCeti.Huber Topology Laurent TensorProduct

variable {A R D B C E : Type} [CommRing A] [CommRing R] [CommRing D] [CommRing B]
    [CommRing C] [CommRing E] [Algebra A R] [Module.Finite A R] [Algebra.Etale A R]
    [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsTateRing D]
    [CompleteSpace D] [T0Space D]

abbrev rightIn (A R D : Type) [CommRing A] [CommRing R] [CommRing D] [Algebra A R]
    [Algebra A D] : R →+* D ⊗[A] R :=
  (Algebra.TensorProduct.includeRight : R →ₐ[A] D ⊗[A] R).toRingHom

/-- The graph over the finite algebra after restriction by a base map. -/
def BaseSteps (σ : A →+* D) (g : R) (fs : List R) : Prop :=
  letI := σ.toAlgebra
  letI := moduleTopology D (D ⊗[A] R)
  letI : IsModuleTopology D (D ⊗[A] R) := ⟨rfl⟩
  letI := IsModuleTopology.isTopologicalRing D (D ⊗[A] R)
  letI : IsTateRing (D ⊗[A] R) := IsTateRing.of_isModuleTopology (A := D)
  Steps g fs (rightIn A R D)

variable [UniformSpace B] [UniformSpace C] [UniformSpace E]
    [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing E]
    [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup E]
    [CompleteSpace B] [CompleteSpace C] [CompleteSpace E]
    [IsTateRing B] [IsTateRing C] [IsTateRing E]
    [T0Space B] [T0Space C] [T0Space E]

omit [Algebra.Etale A R] [Module.Finite A R]
  [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsTateRing D]
  [CompleteSpace D] [T0Space D] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T0Space B] in
private theorem bc_right [Algebra A D] [Algebra A B] (l : D →ₐ[A] B) :
    (bc R l).comp (rightIn A R D) = rightIn A R B := by
  apply RingHom.ext
  intro x
  change bc R l ((1 : D) ⊗ₜ[A] x) = (1 : B) ⊗ₜ[A] x
  rw [bc_tmul,map_one]

set_option maxHeartbeats 2000000 in
theorem BaseSteps.descend (σ : A →+* D) (g : R) (fs : List R)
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
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := D) R
  have : IsModuleTopology B (B ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing B (B ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (B ⊗[A] R)
  have : IsUniformAddGroup (B ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (B ⊗[A] R) := IsTateRing.of_isModuleTopology (A := B)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := B) R
  have : IsModuleTopology C (C ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing C (C ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (C ⊗[A] R)
  have : IsUniformAddGroup (C ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (C ⊗[A] R) := IsTateRing.of_isModuleTopology (A := C)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := C) R
  have : IsModuleTopology E (E ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing E (E ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (E ⊗[A] R)
  have : IsUniformAddGroup (E ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (E ⊗[A] R) := IsTateRing.of_isModuleTopology (A := E)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := E) R
  have ht := strict_tensor (l := L) (r := S) (p := P) (q := Q) R H
  exact Steps.descend g fs ht (rightIn A R D) (rightIn A R B) (rightIn A R C) (rightIn A R E)
    (bc_right L) (bc_right S) (bc_right P) (bc_right Q) hB hC hE

end ScottishNine.Branch
end
