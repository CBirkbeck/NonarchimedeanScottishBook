module

public import TauCeti.RingTheory.Patching.FiniteProjective
public import TauCeti.RingTheory.Trace.Projective

/-! # Detecting isomorphisms and étaleness on an exact square -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TensorProduct
open TauCeti (ExactSquare patchingDiagonal patchingDifference patchingDifference_apply
    patchingDiagonal_apply patchingDifference_tmul)

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower A B D] [IsScalarTower A C D]
    {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

theorem change_tower (f : M →ₗ[A] N) (hb : Function.Bijective (f.baseChange B)) :
    Function.Bijective (f.baseChange D) := by
  have h : Function.Bijective ((f.baseChange B).baseChange D) :=
    ((LinearEquiv.ofBijective _ hb).lTensor D).bijective
  rw [LinearMap.baseChange_baseChange, LinearMap.coe_comp, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, EquivLike.comp_bijective,
    EquivLike.bijective_comp] at h
  exact h

theorem change_comm (f : M →ₗ[A] N) (x : B ⊗[A] M) :
    f.baseChange D ((IsScalarTower.toAlgHom A B D).toLinearMap.rTensor M x) =
      (IsScalarTower.toAlgHom A B D).toLinearMap.rTensor N (f.baseChange B x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b m => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Maps between flat modules are detected by an exact square, even when the two
legs out of its base need not be flat. -/
theorem detect (h : ExactSquare A B C D) [Module.Flat A M] [Module.Flat A N]
    (f : M →ₗ[A] N) (hb : Function.Bijective (f.baseChange B))
    (hc : Function.Bijective (f.baseChange C)) : Function.Bijective f := by
  constructor
  · intro x y hxy
    apply h.injective_patchingDiagonal M
    rw [patchingDiagonal_apply, patchingDiagonal_apply]
    exact Prod.ext (hb.1 (by simp [hxy])) (hc.1 (by simp [hxy]))
  · intro y
    obtain ⟨b, hb'⟩ := hb.2 ((1 : B) ⊗ₜ[A] y)
    obtain ⟨c, hc'⟩ := hc.2 ((1 : C) ⊗ₜ[A] y)
    have hy : patchingDifference A B C D M (b, c) = 0 := by
      apply (change_tower (D := D) f hb).1
      rw [patchingDifference_apply, map_sub, map_zero, change_comm, change_comm]
      simp [hb', hc']
    obtain ⟨x, hx⟩ := (h.exact_patchingDiagonal_patchingDifference M (b, c)).mp hy
    refine ⟨x, h.injective_patchingDiagonal N ?_⟩
    rw [patchingDiagonal_apply] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    rw [patchingDiagonal_apply, patchingDiagonal_apply]
    exact Prod.ext (by simpa using hb') (by simpa using hc')

section Algebra

variable (A) (W : Type) [CommRing W] [Algebra A W] [Module.Finite A W] [Module.Projective A W]

theorem trace_bijective (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale B (B ⊗[A] W)] :
    Function.Bijective ((Algebra.projectiveTraceForm A W).baseChange B) := by
  have he : ⇑(TauCeti.Module.Dual.baseChangeEvaluation (R := A) (M := W) (A := B)) =
      TauCeti.Module.Dual.baseChangeEvaluationEquiv :=
    funext fun z ↦ (TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply z).symm
  have h := (Algebra.etale_iff_projectiveTraceForm_bijective (R := B)
    (S := B ⊗[A] W)).mp inferInstance
  rw [← Algebra.baseChangeEvaluation_comp_projectiveTraceForm_baseChange, LinearMap.coe_comp,
    he, EquivLike.comp_bijective] at h
  exact h

/-- Étaleness of a finite projective algebra descends along an exact square by
perfectness of the trace pairing. -/
theorem etale (h : ExactSquare A B C D) [Algebra.Etale B (B ⊗[A] W)]
    [Algebra.Etale C (C ⊗[A] W)] : Algebra.Etale A W :=
  (Algebra.etale_iff_projectiveTraceForm_bijective (R := A) (S := W)).mpr
    (detect h _ (trace_bijective A W B) (trace_bijective A W C))

end Algebra

end ScottishEighteen.Patch
end
