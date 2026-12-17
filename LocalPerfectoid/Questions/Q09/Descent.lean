module

public import LocalPerfectoid.Questions.Q32.AnalyticTranslationSummand
public import LocalPerfectoid.Shared.NineQuestion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-! # Problem 9. Faithfully flat descent on Tate rings -/

@[expose] public section

namespace ScottishNine
open TauCeti.Huber LocalPerfectoid.ScottishBook

variable (A B : Type*) [CommRing A] [CommRing B]

/-- A faithfully flat projective algebra contains the base ring as a direct
summand. In particular no invertibility assumption on its rank is needed. -/
theorem linear_splitting [Algebra A B] [Module.Projective A B] [Module.FaithfullyFlat A B] :
    ∃ r : B →ₗ[A] A, r 1 = 1 := by
  let ev : (B →ₗ[A] A) →ₗ[A] A :=
    { toFun := fun r ↦ r 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let I : Ideal A := LinearMap.range ev
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective A B)
  have hi : I • (⊤ : Submodule A B) = ⊤ := by
    apply top_unique
    intro b _
    have he : (Finsupp.linearCombination A id) (s 1) * b = b := by rw [hs 1, one_mul]
    rw [← he, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul (I := I) ⟨(Finsupp.lapply i).comp s, rfl⟩
      (Submodule.mem_top : id i * b ∈ (⊤ : Submodule A B))
  have hI := ((Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top A B).mp
    inferInstance).2 I hi
  exact show (1 : A) ∈ I from hI.symm ▸ (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A))

variable [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]

/-- Descent only uses the module topology and the algebraic splitting.
The rings need not be complete, and the map need not be étale. -/
theorem stablyUniform_of_projective [Algebra A B] [Module.Projective A B]
    [Module.FaithfullyFlat A B] [IsModuleTopology A B]
    (he : Continuous (algebraMap A B)) [IsStablyUniform B] : IsStablyUniform A := by
  obtain ⟨r, hr⟩ := linear_splitting A B
  exact Summand.stablyUniform (algebraMap A B) r.toAddMonoidHom hr
    (fun a b ↦ by rw [← Algebra.smul_def]; exact r.map_smul a b) he
      (IsModuleTopology.continuous_of_linearMap r)

variable {A B}
open LocalPerfectoid.IntegralChoice

/-- Faithfully flat finite étale descent, in the original language of Huber
pairs and completed rational sections. -/
theorem problem9_descent {S : Pair A} {T : Pair B} {φ : S.Hom T}
    (hφ : φ.IsFiniteEtale)
    (hff : letI := φ.toRingHom.toAlgebra; Module.FaithfullyFlat A B)
    (P : PairOfDefinition A) (Q : PairOfDefinition B)
    (h : RationalSectionsUniform Q T.plus) : RationalSectionsUniform P S.plus := by
  let := φ.toRingHom.toAlgebra
  have : Module.Finite A B := hφ.finite
  have : Algebra.Etale A B := hφ.etale
  have : IsModuleTopology A B := hφ.isModuleTopology
  have : Module.FaithfullyFlat A B := hff
  have : Module.FinitePresentation A B :=
    Module.FinitePresentation.of_finite_of_finitePresentation A B
  have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  have : IsStablyUniform B :=
    (isStablyUniform_iff_forall_isUniform_completionLocObj Q).mpr
      ((uniform_iff Q T.isRingOfIntegralElements).mp h)
  exact (uniform_iff P S.isRingOfIntegralElements).mpr
    ((isStablyUniform_iff_forall_isUniform_completionLocObj P).mp
      (stablyUniform_of_projective A B φ.continuous_toRingHom))

end ScottishNine
