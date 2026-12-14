module

public import LocalPerfectoid.Questions.Q09.SplitAscent
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Ascent for a finite cover split after stably uniform base change -/

@[expose] public section
noncomputable section
namespace ScottishNine
open TauCeti.Huber LocalPerfectoid.IntegralChoice TensorProduct

variable {A B D ι : Type*} [Fintype ι] [CommRing A] [CommRing B] [CommRing D]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing D]
    [IsTateRing A] [IsTateRing B] [IsTateRing D]

omit [IsTateRing A] [IsTopologicalRing A] in
set_option maxHeartbeats 1000000 in
/-- No continuity assumption on the splitting isomorphism is needed. In
particular, no topology on the tensor product is used. -/
theorem stablyUniform_of_splitting [Algebra A B] [Algebra A D]
    [IsModuleTopology A B] [IsModuleTopology A D] [IsStablyUniform D]
    (l : D →ₗ[A] A) (hl : l 1 = 1)
    (φ : (B ⊗[A] D) ≃ₐ[A] (ι → D)) : IsStablyUniform B := by
  classical
  let w : B ⊗[A] D →ₗ[B] B := ((Algebra.linearMap A B).comp l).liftBaseChange B
  have hw : w 1 = 1 := by
    change w ((1:B) ⊗ₜ[A] (1:D)) = 1
    simp [w,hl]
  let f : B →ₐ[A] (ι → D) := φ.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let r : (ι → D) →ₗ[A] B := (w.restrictScalars A).comp φ.symm.toLinearEquiv.toLinearMap
  have hr : r 1 = 1 := by
    change w (φ.symm 1) = 1
    rw [map_one, hw]
  have hr' (x : B) (y : ι → D) : r (f x * y) = x * r y := by
    change w (φ.symm (φ (x ⊗ₜ[A] (1:D)) * y)) = x * w (φ.symm y)
    rw [map_mul,φ.symm_apply_apply]
    have h := w.map_smul x (φ.symm y)
    rw [Algebra.smul_def] at h
    exact h
  let e (i : ι) := (Pi.evalRingHom (fun _ : ι ↦ D) i).comp f.toRingHom
  let b (i : ι) := r.comp (LinearMap.single A (fun _ : ι ↦ D) i)
  refine stablyUniform_of_family (B := fun _ : ι ↦ D) e (fun i ↦ (b i).toAddMonoidHom)
    ?_ ?_ ?_ ?_
  · intro i a d
    change r (Pi.single i (f a i * d)) = a * r (Pi.single i d)
    rw [← hr']
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  · intro i
    have : ContinuousSMul A D := IsModuleTopology.toContinuousSMul A D
    exact (continuous_apply i).comp (IsModuleTopology.continuous_of_linearMap f.toLinearMap)
  · intro i
    have : ContinuousSMul A B := IsModuleTopology.toContinuousSMul A B
    exact IsModuleTopology.continuous_of_linearMap (b i)
  · change ∑ i : ι, r (Pi.single i (1 : D)) = 1
    rw [← map_sum]
    convert hr using 2
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h
      exact Pi.single_eq_of_ne (Ne.symm h) _
    · simp

/-- Rational sections on the extension for any choice of pair of definition.
The splitting cover can be different from the original base. -/
theorem problem9_splitting_cover {S : Pair A} {T : Pair B} {U : Pair D}
    {φ : S.Hom T} {ψ : S.Hom U} (hf : φ.IsFiniteEtale) (hg : ψ.IsFiniteEtale)
    (hff : letI := ψ.toRingHom.toAlgebra; Module.FaithfullyFlat A D)
    (split : letI := φ.toRingHom.toAlgebra
             letI := ψ.toRingHom.toAlgebra
             (B ⊗[A] D) ≃ₐ[A] (ι → D))
    (P : PairOfDefinition D) (Q : PairOfDefinition B)
    (h : RationalSectionsUniform P U.plus) : RationalSectionsUniform Q T.plus := by
  let := φ.toRingHom.toAlgebra
  let := ψ.toRingHom.toAlgebra
  have : IsModuleTopology A B := hf.isModuleTopology
  have : IsModuleTopology A D := hg.isModuleTopology
  have : Module.Finite A D := hg.finite
  have : Algebra.Etale A D := hg.etale
  have : Module.FaithfullyFlat A D := hff
  have : Module.FinitePresentation A D :=
    Module.FinitePresentation.of_finite_of_finitePresentation A D
  have : Module.Projective A D := Module.Flat.projective_of_finitePresentation
  have : IsStablyUniform D :=
    (isStablyUniform_iff_forall_isUniform_completionLocObj P).mpr
      ((uniform_iff P U.isRingOfIntegralElements).mp h)
  obtain ⟨l,hl⟩ := linear_splitting A D
  exact (uniform_iff Q T.isRingOfIntegralElements).mpr
    ((isStablyUniform_iff_forall_isUniform_completionLocObj Q).mp
      (stablyUniform_of_splitting l hl split))

/-- Algebraic splitting over the original base is sufficient for ascent,
without a separate comparison of topologies or plus rings. -/
theorem problem9_split_ascent {S : Pair A} {T : Pair B} {φ : S.Hom T}
    (hf : φ.IsFiniteEtale)
    (split : letI := φ.toRingHom.toAlgebra; B ≃ₐ[A] (ι → A))
    (P : PairOfDefinition A) (Q : PairOfDefinition B)
    (h : RationalSectionsUniform P S.plus) : RationalSectionsUniform Q T.plus := by
  let := φ.toRingHom.toAlgebra
  have : IsModuleTopology A B := hf.isModuleTopology
  have : ContinuousSMul A B := IsModuleTopology.toContinuousSMul A B
  have : IsStablyUniform A :=
    (isStablyUniform_iff_forall_isUniform_completionLocObj P).mpr
      ((uniform_iff P S.isRingOfIntegralElements).mp h)
  have hs : IsStablyUniform B :=
    problem9_split split.toRingEquiv
      (IsModuleTopology.continuous_of_linearMap split.toLinearEquiv.toLinearMap)
      (IsModuleTopology.continuous_of_linearMap split.symm.toLinearEquiv.toLinearMap)
  exact (uniform_iff Q T.isRingOfIntegralElements).mpr
    ((isStablyUniform_iff_forall_isUniform_completionLocObj Q).mp hs)

end ScottishNine
end
