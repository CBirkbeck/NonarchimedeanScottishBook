module

public import LocalPerfectoid.Questions.Q09.AnalyticStrict
public import LocalPerfectoid.Questions.Q09.EtaleCut

/-!
# Finite étale base change of analytic cuts

Use the projective splitting for exactness, completeness of the finite
module topology on each term, and analytic open mapping for strictness.
-/

@[expose] public section
noncomputable section

namespace ScottishNine.Analytic

open TauCeti.Huber Topology TensorProduct ScottishThirty.Patching ScottishNine.Laurent

variable {A D B C E : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C] [CommRing E]
    [Algebra A D] [Algebra A B] [Algebra A C] [Algebra A E]
    (R : Type) [CommRing R] [Algebra A R]
    {l : D →ₐ[A] B} {r : D →ₐ[A] C} {p : B →ₐ[A] E} {q : C →ₐ[A] E}

variable [UniformSpace D] [UniformSpace B] [UniformSpace C] [UniformSpace E]
    [IsTopologicalRing D] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing E]
    [IsUniformAddGroup D] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup E]
    [CompleteSpace D] [CompleteSpace B] [CompleteSpace C] [CompleteSpace E]
    [IsHuberRing D] [IsHuberRing B] [IsHuberRing C] [IsHuberRing E]
    [T0Space D] [T0Space B] [T0Space C] [T0Space E]
    [Module.Finite A R] [Algebra.Etale A R]

theorem complete_tensor [UniformSpace (D ⊗[A] R)]
    [IsUniformAddGroup (D ⊗[A] R)] [IsModuleTopology D (D ⊗[A] R)] :
    CompleteSpace (D ⊗[A] R) ∧ T2Space (D ⊗[A] R) := by
  have : Module.FinitePresentation D (D ⊗[A] R) :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective D (D ⊗[A] R) := Module.Flat.projective_of_finitePresentation
  exact (isNaturallyComplete_iff (A := D) (M := D ⊗[A] R)).mp IsNaturallyComplete.of_projective

set_option maxHeartbeats 2200000 in
/-- Finite étale base change of a strictly exact binary cut, with the usual finite
module topologies on the tensor products. No uniformity of the extension is used. -/
theorem strict_tensor (hD : Ideal.span {x : D | IsTopologicallyNilpotent x} = ⊤)
    (H : StrictCut l.toRingHom r.toRingHom p.toRingHom q.toRingHom) :
    letI := moduleTopology D (D ⊗[A] R)
    letI := moduleTopology B (B ⊗[A] R)
    letI := moduleTopology C (C ⊗[A] R)
    letI := moduleTopology E (E ⊗[A] R)
    StrictCut (bc R l) (bc R r) (bc R p) (bc R q) := by
  let := moduleTopology D (D ⊗[A] R)
  let := moduleTopology B (B ⊗[A] R)
  let := moduleTopology C (C ⊗[A] R)
  let := moduleTopology E (E ⊗[A] R)
  have : IsModuleTopology D (D ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing D (D ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (D ⊗[A] R)
  have : IsUniformAddGroup (D ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsHuberRing (D ⊗[A] R) := IsHuberRing.of_isModuleTopology (A := D)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := D) R
  have : IsModuleTopology B (B ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing B (B ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (B ⊗[A] R)
  have : IsUniformAddGroup (B ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsHuberRing (B ⊗[A] R) := IsHuberRing.of_isModuleTopology (A := B)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := B) R
  have : IsModuleTopology C (C ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing C (C ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (C ⊗[A] R)
  have : IsUniformAddGroup (C ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsHuberRing (C ⊗[A] R) := IsHuberRing.of_isModuleTopology (A := C)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := C) R
  have : IsModuleTopology E (E ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing E (E ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (E ⊗[A] R)
  have : IsUniformAddGroup (E ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsHuberRing (E ⊗[A] R) := IsHuberRing.of_isModuleTopology (A := E)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := E) R
  have : Module.FinitePresentation A R := Module.FinitePresentation.of_finite_of_finitePresentation A R
  have : Module.Projective A R := Module.Flat.projective_of_finitePresentation
  have := IsModuleTopology.toContinuousSMul D (D ⊗[A] R)
  have hDR := span_map hD (continuous_algebraMap D (D ⊗[A] R))
  exact strict_of_complete hDR (tensor_cut R H.toCut) (continuous_bc R H.cl) (continuous_bc R H.cr)
    (continuous_bc R H.cp) (continuous_bc R H.cq)

end ScottishNine.Analytic

end
