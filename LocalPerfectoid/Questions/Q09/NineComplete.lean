module

public import LocalPerfectoid.Questions.Q09.NineTopology
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.RationalSubset
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Transport

@[expose] public section

namespace ScottishNine

open TauCeti.Huber LocalPerfectoid.IntegralChoice UniformSpace
open TauCeti.ValuationSpectrum CategoryTheory TopologicalSpace
open scoped TensorProduct

universe u

/-! # Completion of the counterexample

The rational section rings are unchanged by completion. The map on
completions of finite free algebras is algebraically the base change to the
completed source, with its finite module topology. Neither step needs a
noetherian or a Tate hypothesis.
-/

section Rational

/- The next proof adapts the presheaf argument in TauCeti.Huber.isStablyUniform_completion_iff
(TauCeti/AlgebraicGeometry/AdicSpace/Spa/StructurePresheaf/StableUniform.lean,
copyright 2026 The Tau Ceti contributors, Apache 2.0) to the non-Tate formulation. -/

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsHuberRing A]

/-- Passing to a completion leaves uniformity of all rational sections
unchanged. We use the completion isomorphism of presheaves, so this also
works for pairs with nonanalytic points. -/
theorem rationalSectionsUniform_completion_iff (P : PairOfDefinition A)
    (Q : PairOfDefinition (Completion A)) (S : Pair A) :
    RationalSectionsUniform Q S.completion.plus ↔ RationalSectionsUniform P S.plus := by
  rw [Pair.completion_plus]
  have hiso (V : Opens ↥(spa S.plus)) :
      IsUniform ((presentationLimitPresheaf P S.plus).obj (Opposite.op V)) ↔
        IsUniform ((presentationLimitPresheaf Q (completionPlus S.plus)).obj
          (Opposite.op ((Opens.map (spaCompletionTopHom S.plus)).obj V))) := by
    have h := Iso.isUniform_iff <| TauCeti.TopCommRingCat.isCompleteSeparated.ι.mapIso <|
      (presentationLimitPresheafCompletionIso P Q
        S.isRingOfIntegralElements.isPowerBounded_of_mem).app (Opposite.op V)
    rwa [TopCat.Presheaf.pushforward_obj_obj] at h
  have hrat (V : Opens ↥(spa S.plus)) :
      (Opens.map (spaCompletionTopHom S.plus)).obj V ∈
        spaRationalOpens (completionPlus S.plus) ↔ V ∈ spaRationalOpens S.plus := by
    rw [mem_spaRationalOpens, mem_spaRationalOpens]
    exact spaCompletionHomeomorph_preimage_mem_spaRationalFamily_iff _
  refine ⟨fun h V hV => (hiso V).mpr (h _ ((hrat V).mpr hV)), fun h W hW => ?_⟩
  let V : Opens ↥(spa S.plus) :=
    ⟨spaCompletionHomeomorph _ '' W, (spaCompletionHomeomorph _).isOpenMap _ W.isOpen⟩
  have hVW : (Opens.map (spaCompletionTopHom S.plus)).obj V = W :=
    Opens.ext <| (spaCompletionHomeomorph _).preimage_image _
  rw [← hVW] at hW ⊢
  exact (hiso V).mp (h V ((hrat V).mp hW))

theorem completion_plus_top (S : Pair A) (h : S.plus = ⊤) : S.completion.plus = ⊤ := by
  rw [Pair.completion_plus, h, completionPlus_def]
  apply SetLike.coe_injective
  rw [Completion.coe_topologicalClosure_map_coeRingHom, Subring.coe_top, Set.image_univ,
    Completion.denseRange_coe.closure_range, Subring.coe_top]

end Rational

section FiniteFree

-- Use the scalar actions from the displayed algebra maps throughout this section.
attribute [-instance] UniformSpace.Completion.instSMul

variable (A B : Type u) [CommRing A] [CommRing B] [UniformSpace A] [UniformSpace B]
  [IsUniformAddGroup A] [IsUniformAddGroup B] [IsTopologicalRing A] [IsTopologicalRing B]
  [Algebra A B] [IsModuleTopology A B] [Module.Finite A B] [Module.Free A B] [Algebra.Etale A B]

/-- Completing a finite free étale algebra yields a finite étale algebra
with the finite module topology. Base change and completion agree because
both sides have the same finite free coordinates. -/
theorem completed_finite_free_etale :
    letI := (Completion.mapRingHom (algebraMap A B) (continuous_algebraMap A B)).toAlgebra
    Module.Finite (Completion A) (Completion B) ∧
      Algebra.Etale (Completion A) (Completion B) ∧
      IsModuleTopology (Completion A) (Completion B) := by
  classical
  let _ := (Completion.mapRingHom (algebraMap A B) (continuous_algebraMap A B)).toAlgebra
  have hmap (a : A) : algebraMap (Completion A) (Completion B) (a : Completion A) =
      (algebraMap A B a : Completion B) :=
    Completion.mapRingHom_coe (continuous_algebraMap A B) a
  have _ : ContinuousSMul (Completion A) (Completion B) :=
    continuousSMul_of_algebraMap _ _ Completion.continuous_map
  let _ : Algebra A (Completion B) := ((Completion.coeRingHom : B →+* Completion B).comp
    (algebraMap A B)).toAlgebra
  have _ : IsScalarTower A (Completion A) (Completion B) :=
    IsScalarTower.of_algebraMap_eq (fun a => (hmap a).symm)
  let j : B →ₐ[A] Completion B := { Completion.coeRingHom with commutes' := fun _ => rfl }
  let φ : Completion A ⊗[A] B →ₐ[Completion A] Completion B :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) j (fun _ _ => Commute.all _ _)
  have ht (b : B) : φ (1 ⊗ₜ[A] b) = (b : Completion B) := by
    change (Algebra.ofId (Completion A) (Completion B)) 1 * j b = _
    rw [map_one, one_mul]
    rfl
  let ι := Module.Free.ChooseBasisIndex A B
  let e : Module.Basis ι A B := Module.Free.chooseBasis A B
  let e' := e.baseChange (Completion A)
  let f : (ι → Completion A) →ₗ[Completion A] Completion B :=
    φ.toLinearMap.comp e'.equivFun.symm.toLinearMap
  let g : Completion B → (ι → Completion A) :=
    fun b i => Completion.map (e.coord i) b
  have hf : Continuous f := IsModuleTopology.continuous_of_linearMap f
  have hg : Continuous g := continuous_pi fun _ => Completion.continuous_map
  have hg' (b : B) : g (b : Completion B) = fun i => (e.equivFun b i : Completion A) := by
    ext i
    exact Completion.map_coe (uniformContinuous_of_continuousAt_zero (e.coord i)
      (IsModuleTopology.continuous_of_linearMap (e.coord i)).continuousAt) b
  have hf' (a : ι → A) : f (fun i => (a i : Completion A)) =
      ((e.equivFun.symm a : B) : Completion B) := by
    change φ (e'.equivFun.symm _) = (Completion.coeRingHom : B →+* Completion B) _
    simp only [e', Module.Basis.equivFun_symm_apply, Module.Basis.baseChange_apply, map_sum,
      ht, Algebra.smul_def, AlgHom.commutes, hmap, map_mul, Completion.coeRingHom_apply]
  have hfg : f ∘ g = id := by
    refine Completion.denseRange_coe.equalizer (hf.comp hg) continuous_id ?_
    funext b
    change f (g (b : Completion B)) = (b : Completion B)
    rw [hg', hf', LinearEquiv.symm_apply_apply]
  have hgf : g ∘ f = id := by
    have hd : DenseRange (fun a : ι → A => fun i => (a i : Completion A)) :=
      DenseRange.piMap (fun _ => Completion.denseRange_coe)
    refine hd.equalizer (hg.comp hf) continuous_id ?_
    funext a
    change g (f (fun i => (a i : Completion A))) = fun i => (a i : Completion A)
    rw [hf', hg', LinearEquiv.apply_symm_apply]
  have hbij : Function.Bijective f :=
    ⟨Function.LeftInverse.injective (g := g) (congrFun hgf),
      Function.RightInverse.surjective (g := g) (congrFun hfg)⟩
  have hφ : Function.Bijective φ :=
    (Function.Bijective.of_comp_iff _ e'.equivFun.symm.bijective).mp hbij
  let F := LinearEquiv.ofBijective f hbij
  have hinv : (⇑F.symm) = g := by
    funext b
    exact F.injective ((F.apply_symm_apply b).trans (congrFun hfg b).symm)
  refine ⟨Module.Finite.of_surjective f hbij.surjective,
    Algebra.Etale.of_equiv (AlgEquiv.ofBijective φ hφ), ?_⟩
  have hF : Continuous (⇑F.symm) := hinv.symm ▸ hg
  exact IsModuleTopology.iso (R := Completion A) (⟨F, hf, hF⟩ :
    (ι → Completion A) ≃L[Completion A] Completion B)

end FiniteFree

/-- The stronger failure with both Huber rings complete and Hausdorff,
and with the full rings of integral elements on both sides. -/
def CompleteCounterexample : Prop :=
  ∃ (A B : Type u) (_ : CommRing A) (_ : CommRing B)
    (_ : UniformSpace A) (_ : UniformSpace B)
    (_ : IsUniformAddGroup A) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing A) (_ : IsTopologicalRing B)
    (_ : IsHuberRing A) (_ : IsHuberRing B)
    (_ : T2Space A) (_ : T2Space B) (_ : CompleteSpace A) (_ : CompleteSpace B)
    (S : Pair A) (T : Pair B) (f : S.Hom T) (P : PairOfDefinition A) (Q : PairOfDefinition B),
    S.plus = ⊤ ∧ T.plus = ⊤ ∧ f.IsFiniteEtale ∧
    RationalSectionsUniform P S.plus ∧ ¬ RationalSectionsUniform Q T.plus

theorem CompleteCounterexample.not_question9 (h : CompleteCounterexample.{u}) :
    ¬ ScottishBookQuestions.Question9.{u} := by
  obtain ⟨A, B, _, _, _, _, _, _, _, _, _, _, _, _, _, _, S, T, f, P, Q, -, -, hf, hP, hQ⟩ := h
  exact fun h' => hQ (h' S T f hf P Q hP)

section Application

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Free A B] [Algebra.Etale A B]

/-- Complete the two rings in the finite free counterexample, using the
separated completions of their additive uniformities. -/
theorem complete_counterexample_of_bound (π : A)
    (hA : ∀ (T : Finset A) (s : A), Bound π T s)
    (hB : ∃ s : B, ¬ Bound (algebraMap A B π) {algebraMap A B π} s) :
    CompleteCounterexample.{u} := by
  let _ := (Ideal.span {π}).adicTopology
  let _ := (Ideal.span {algebraMap A B π}).adicTopology
  have _ := isHuberRing_adicTopology (Ideal.span {π}) (Submodule.fg_span_singleton π)
  have _ := isHuberRing_adicTopology (Ideal.span {algebraMap A B π})
    (Submodule.fg_span_singleton (algebraMap A B π))
  have _ := isModuleTopology_adic (B := B) π
  let _ := IsTopologicalAddGroup.rightUniformSpace A
  let _ := IsTopologicalAddGroup.rightUniformSpace B
  have _ : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  have _ : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  obtain ⟨S, T, _, P, Q, hS, hT, -, -, hP, hQ⟩ := adic_witness_of_bound π hA hB
  let _ := (Completion.mapRingHom (algebraMap A B) (continuous_algebraMap A B)).toAlgebra
  obtain ⟨hfin, het, htop⟩ := completed_finite_free_etale A B
  let S' := S.completion
  let T' := S'.finiteAlgebra (Completion B)
  have hS' : S'.plus = ⊤ := completion_plus_top S hS
  have hT' : T'.plus = ⊤ := finiteAlgebra_plus_top S' hS'
  refine ⟨Completion A, Completion B, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, S', T',
    Pair.finiteAlgebra.algebraHom S' (Completion B), P.completion, Q.completion, hS', hT',
    Pair.finiteAlgebra.isFiniteEtale_algebraHom S' (Completion B),
    (rationalSectionsUniform_completion_iff P P.completion S).mpr hP, ?_⟩
  rw [hT', ← completion_plus_top T hT, rationalSectionsUniform_completion_iff Q Q.completion T]
  exact hQ

end Application

end ScottishNine
