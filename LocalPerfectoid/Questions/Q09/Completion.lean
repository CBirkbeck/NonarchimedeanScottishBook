module

public import LocalPerfectoid.Questions.Q09.PerfectAscent
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StableUniform

/-! # Removing separatedness and completeness from finite étale ascent

The comparison from the algebraic base change to the completed algebra
has a continuous inverse by the universal property of completion. The
finite projective summand over the completed ring is already complete.
-/

@[expose] public section
noncomputable section
namespace ScottishNine
open TauCeti.Huber UniformSpace TensorProduct

section
attribute [-instance] UniformSpace.Completion.instSMul

variable (A B : Type) [CommRing A] [CommRing B] [UniformSpace A] [UniformSpace B]
  [IsUniformAddGroup A] [IsUniformAddGroup B] [IsTopologicalRing A] [IsTopologicalRing B]
  [IsTateRing A] [IsTateRing B]
  [Algebra A B] [IsModuleTopology A B] [Module.Finite A B] [Algebra.Etale A B]

set_option maxHeartbeats 800000 in
/-- Completion of a finite étale map has the finite module topology
and is finite étale, without a freeness or noetherianity hypothesis. -/
theorem completed_finite_etale :
    letI := (Completion.mapRingHom (algebraMap A B) (continuous_algebraMap A B)).toAlgebra
    Module.Finite (Completion A) (Completion B) ∧
      Algebra.Etale (Completion A) (Completion B) ∧
      IsModuleTopology (Completion A) (Completion B) := by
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
  let M := Completion A ⊗[A] B
  let : TopologicalSpace M := moduleTopology (Completion A) M
  have : IsModuleTopology (Completion A) M := ⟨rfl⟩
  have : Module.Finite (Completion A) M := by unfold M; infer_instance
  have : Algebra.Etale (Completion A) M := by unfold M; infer_instance
  have : IsTopologicalRing M := IsModuleTopology.isTopologicalRing (Completion A) M
  let : UniformSpace M := IsTopologicalAddGroup.rightUniformSpace M
  have : IsUniformAddGroup M := isUniformAddGroup_of_addCommGroup
  have : Module.FinitePresentation (Completion A) M :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective (Completion A) M := Module.Flat.projective_of_finitePresentation
  obtain ⟨hm,ht⟩ := (isNaturallyComplete_iff (A := Completion A) (M := M)).mp
    IsNaturallyComplete.of_projective
  let f : M →ₐ[Completion A] Completion B :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) j (fun _ _ => Commute.all _ _)
  have hf : Continuous f := IsModuleTopology.continuous_of_linearMap f.toLinearMap
  let e : B →ₐ[A] M := Algebra.TensorProduct.includeRight
  have : ContinuousSMul (Completion A) M := IsModuleTopology.toContinuousSMul (Completion A) M
  have he : Continuous e.toRingHom := by
    apply IsModuleTopology.continuous_of_ringHom (R := A)
    exact ((continuous_algebraMap (Completion A) M).comp (Completion.continuous_coe A)).congr
      (fun a ↦ by
        change algebraMap (Completion A) M (algebraMap A (Completion A) a) = e (algebraMap A B a)
        rw [e.commutes,IsScalarTower.algebraMap_apply A (Completion A) M])
  let g := Completion.extensionHom e.toRingHom he
  have hg : Continuous g := Completion.continuous_extension
  have hg' (b : B) : g (b : Completion B) = e b := Completion.extensionHom_coe _ _ _
  have hf' (b : B) : f (e b) = (b : Completion B) := by
    change (Algebra.ofId (Completion A) (Completion B)) 1 * j b = _
    rw [map_one,one_mul]
    rfl
  have hfg : f ∘ g = id := by
    refine Completion.denseRange_coe.equalizer (hf.comp hg) continuous_id ?_
    funext b
    exact (congrArg f (hg' b)).trans (hf' b)
  have hw (a : Completion A) :
      g (algebraMap (Completion A) (Completion B) a) = algebraMap (Completion A) M a := by
    refine Completion.induction_on a (isClosed_eq
      (hg.comp (continuous_algebraMap (Completion A) (Completion B)))
      (continuous_algebraMap (Completion A) M)) ?_
    intro a
    rw [hmap,hg',e.commutes,IsScalarTower.algebraMap_apply A (Completion A) M]
    rfl
  have hgf : Function.LeftInverse g f := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul a b =>
      have heq : a ⊗ₜ[A] b = algebraMap (Completion A) M a * e b := by
        change _ = (a ⊗ₜ[A] (1:B)) * ((1 : Completion A) ⊗ₜ[A] b)
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      rw [heq,map_mul,hf',f.commutes,map_mul,hw,hg']
  have hbij : Function.Bijective f :=
    ⟨hgf.injective,Function.RightInverse.surjective (g := g) (congrFun hfg)⟩
  let F := AlgEquiv.ofBijective f hbij
  have hinv : (⇑F.symm) = g := by
    funext b
    exact F.injective ((F.apply_symm_apply b).trans (congrFun hfg b).symm)
  refine ⟨Module.Finite.of_surjective f.toLinearMap hbij.surjective,
    Algebra.Etale.of_equiv F, ?_⟩
  have hF : Continuous (⇑F.symm) := hinv.symm ▸ hg
  exact IsModuleTopology.iso (R := Completion A) (⟨F.toLinearEquiv, hf, hF⟩ :
    M ≃L[Completion A] Completion B)

end
end ScottishNine
end
