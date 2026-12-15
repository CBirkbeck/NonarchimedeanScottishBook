module

public import LocalPerfectoid.Questions.Q09.GraphComparison
public import LocalPerfectoid.Questions.Q09.GlobalSteps
public import LocalPerfectoid.Questions.Q09.Completion
public import LocalPerfectoid.Questions.Q09.Descent

/-! # Finite étale ascent of stable uniformity for Tate rings -/

@[expose] public section
noncomputable section
namespace ScottishNine
open TauCeti TauCeti.Huber Topology UniformSpace TensorProduct Branch
open LocalPerfectoid.IntegralChoice

section

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    [Module.Finite A R] [Algebra.Etale A R]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
    [IsModuleTopology A R] [IsStablyUniform A]

omit [IsUniformAddGroup R] in
private theorem stable_zero [Subsingleton R] : IsStablyUniform R where
  isUniform_rationalLocalization P T s hT := by
    let d := P.hasDenominatorPower_of_isOpen_span T s (Localization.Away s) hT
    let := P.locUniformSpace T s (Localization.Away s) d
    have := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) d
    have := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) d
    have := P.isHuberRing_locUniformSpace T s (Localization.Away s) d
    have : Subsingleton (Localization.Away s) := subsingleton_of_zero_eq_one (by
      simpa using congrArg (algebraMap R (Localization.Away s)) (Subsingleton.elim 0 1))
    apply isUniform_completion_iff.mpr
    exact isUniform_iff.mpr ((isBounded_singleton 0).subset fun a _ ↦
      Set.mem_singleton_iff.mpr (Subsingleton.elim a 0))

set_option maxHeartbeats 1000000 in
/-- Ascent over a complete Hausdorff Tate base. -/
theorem stablyUniform_finite_etale_complete [CompleteSpace A] [T2Space A] :
    IsStablyUniform R := by
  rcases subsingleton_or_nontrivial R with h|h
  · exact stable_zero
  have : Nontrivial A := (algebraMap A R).domain_nontrivial
  have : ContinuousSMul A R := IsModuleTopology.toContinuousSMul A R
  obtain ⟨ϖ,hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let := moduleTopology A (A ⊗[A] R)
  have : IsModuleTopology A (A ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A (A ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (A ⊗[A] R)
  have : IsUniformAddGroup (A ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (A ⊗[A] R) := IsTateRing.of_isModuleTopology (A := A)
  obtain ⟨_, _⟩ := Laurent.complete_tensor (A := A) (D := A) R
  let e := Algebra.TensorProduct.lid A R
  have hi : IsUniformInducing (rightIn A R A) := by
    have hm : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    have hn : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
    have he : IsInducing e.symm := (show R ≃ₜ A ⊗[A] R from
      ⟨e.symm.toEquiv,hn,hm⟩).isInducing
    exact AddMonoidHom.isUniformInducing_of_isInducing (f := rightIn A R A) he
  have hd : DenseRange (rightIn A R A) := e.symm.surjective.denseRange
  apply Graph.stable_of_steps _ hi hd (hϖ.map (continuous_algebraMap A R))
  intro T g _ n
  rw [← map_pow]
  exact global_steps (hϖ.isUnit.pow n) g T.toList

attribute [-instance] UniformSpace.Completion.instSMul

include A in
/-- General finite étale ascent with the natural module topology. -/
theorem stablyUniform_finite_etale : IsStablyUniform R := by
  let := (Completion.mapRingHom (algebraMap A R) (continuous_algebraMap A R)).toAlgebra
  obtain ⟨hf,he,hm⟩ := completed_finite_etale A R
  have : IsStablyUniform (Completion A) := isStablyUniform_completion_iff.mpr inferInstance
  exact isStablyUniform_completion_iff.mp (stablyUniform_finite_etale_complete
    (A := Completion A) (R := Completion R))

end

section
variable {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTateRing A] [IsTateRing B]
  {S : Pair A} {T : Pair B} {φ : S.Hom T}

/-- Finite étale ascent for the actual rational sections of Tate Huber pairs. -/
theorem problem9_tate_ascent (hφ : φ.IsFiniteEtale)
    (P : PairOfDefinition A) (Q : PairOfDefinition B)
    (h : RationalSectionsUniform P S.plus) : RationalSectionsUniform Q T.plus := by
  let := φ.toRingHom.toAlgebra
  have : Module.Finite A B := hφ.finite
  have : Algebra.Etale A B := hφ.etale
  have : IsModuleTopology A B := hφ.isModuleTopology
  let := IsTopologicalAddGroup.rightUniformSpace A
  let := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  have : IsStablyUniform A :=
    (isStablyUniform_iff_forall_isUniform_completionLocObj P).mpr
      ((uniform_iff P S.isRingOfIntegralElements).mp h)
  exact (uniform_iff Q T.isRingOfIntegralElements).mpr
    ((isStablyUniform_iff_forall_isUniform_completionLocObj Q).mp
      (stablyUniform_finite_etale (A := A)))

/-- A faithfully flat finite étale map of Tate pairs preserves and
reflects stable uniformity. -/
theorem problem9_tate_iff (hφ : φ.IsFiniteEtale)
    (hff : letI := φ.toRingHom.toAlgebra; Module.FaithfullyFlat A B)
    (P : PairOfDefinition A) (Q : PairOfDefinition B) :
    RationalSectionsUniform P S.plus ↔ RationalSectionsUniform Q T.plus :=
  ⟨problem9_tate_ascent hφ P Q,problem9_descent hφ hff P Q⟩

end
end ScottishNine
end
