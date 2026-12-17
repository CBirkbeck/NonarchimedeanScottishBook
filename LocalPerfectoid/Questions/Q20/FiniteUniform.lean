module
public import LocalPerfectoid.Questions.Q20.OpenTopology
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Smooth.Flat

/-! # Canonical uniform structure on the finite étale open pieces -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber

/-- The additive uniform structure of the finite module topology. -/
@[instance_reducible] def finiteUniform (S T : Type) [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S]
    [CommRing T] [Algebra S T] [Module.Finite S T] : UniformSpace T :=
  letI : TopologicalSpace T := moduleTopology S T
  letI := IsModuleTopology.isTopologicalAddGroup S T
  IsTopologicalAddGroup.rightUniformSpace T

/-- A finite étale algebra over a complete Hausdorff uniform Tate ring
has these same properties for the finite module topology. -/
theorem finite_properties (S T : Type) [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsTateRing S] [CompleteSpace S] [T2Space S] [IsUniform S]
    [CommRing T] [Algebra S T] [Module.Finite S T] [Algebra.Etale S T] :
    letI := finiteUniform S T
    ∃ (_ : IsUniformAddGroup T) (_ : IsTopologicalRing T) (_ : IsModuleTopology S T)
      (_ : IsTateRing T), T2Space T ∧ CompleteSpace T ∧ IsUniform T := by
  let := finiteUniform S T
  have hm : IsModuleTopology S T := ⟨rfl⟩
  have hr : IsTopologicalRing T := IsModuleTopology.isTopologicalRing S T
  have hg : IsUniformAddGroup T := by
    exact isUniformAddGroup_of_addCommGroup
  have ht : IsTateRing T := IsTateRing.of_isModuleTopology (A := S)
  have : Module.FinitePresentation S T :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective S T := Module.Flat.projective_of_finitePresentation
  obtain ⟨hc, h₂⟩ :=
    (isNaturallyComplete_iff (A := S) (M := T)).mp IsNaturallyComplete.of_projective
  exact ⟨hg, hr, hm, ht, h₂, hc, IsUniform.of_isModuleTopology_of_etale (A := S)⟩

theorem finite_family {ι : Type} (S T : ι → Type)
    [∀ i, CommRing (S i)] [∀ i, UniformSpace (S i)] [∀ i, IsUniformAddGroup (S i)]
    [∀ i, IsTopologicalRing (S i)] [∀ i, IsTateRing (S i)] [∀ i, CompleteSpace (S i)]
    [∀ i, T2Space (S i)] [∀ i, IsUniform (S i)] [∀ i, CommRing (T i)]
    [∀ i, Algebra (S i) (T i)] [∀ i, Module.Finite (S i) (T i)]
    [∀ i, Algebra.Etale (S i) (T i)] :
    letI : ∀ i, UniformSpace (T i) := fun i ↦ finiteUniform (S i) (T i)
    ∃ (_ : ∀ i, IsUniformAddGroup (T i)) (_ : ∀ i, IsTopologicalRing (T i))
      (_ : ∀ i, IsModuleTopology (S i) (T i)) (_ : ∀ i, IsTateRing (T i)),
      (∀ i, T2Space (T i)) ∧ (∀ i, CompleteSpace (T i)) ∧ ∀ i, IsUniform (T i) := by
  let : ∀ i, UniformSpace (T i) := fun i ↦ finiteUniform (S i) (T i)
  choose hg hr hm ht h using fun i ↦ finite_properties (S i) (T i)
  exact ⟨hg, hr, hm, ht, fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩

end ScottishTwenty.Shell
end
