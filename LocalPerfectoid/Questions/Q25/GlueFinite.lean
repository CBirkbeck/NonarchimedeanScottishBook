module
public import LocalPerfectoid.Questions.Q25.FinitePatch
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Range

/-! # Effective descent for finite modules over a strict square

The kernel construction adapts the one for projective data in Tau Ceti's
`RingTheory.Patching.FiniteProjective` (copyright 2026 the Tau Ceti
contributors, Apache 2.0), using flatness of the overlap instead.
An injective submodule of the sections already surjecting on both sides
has no relations after either base change, since its relation datum has
no global sections. This avoids a projective resolution.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Descent
open TauCeti TauCeti.Huber PatchingData TensorProduct CategoryTheory ScottishNine.Laurent

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D]

private theorem ker_equiv [Module.Flat B D] [Module.Flat C D]
    {E Z : PatchingData A B C D} (g : E ⟶ Z)
    (hs : Function.Surjective (Hom.left g)) (ht : Function.Surjective (Hom.right g)) :
    ∃ t : D ⊗[B] LinearMap.ker (Hom.left g) ≃ₗ[D] D ⊗[C] LinearMap.ker (Hom.right g),
      ∀ x, (LinearMap.ker (Hom.right g)).subtype.baseChange D (t x) =
        E.transition ((LinearMap.ker (Hom.left g)).subtype.baseChange D x) := by
  let m := (LinearMap.ker (Hom.left g)).subtype
  let n := (LinearMap.ker (Hom.right g)).subtype
  have hm : Function.Injective (m.baseChange D) :=
    Module.Flat.lTensor_preserves_injective_linearMap m (Submodule.injective_subtype _)
  have hn : Function.Injective (n.baseChange D) :=
    Module.Flat.lTensor_preserves_injective_linearMap n (Submodule.injective_subtype _)
  have he : (LinearMap.range (m.baseChange D)).map (E.transition : _ →ₗ[D] _) =
      LinearMap.range (n.baseChange D) := by
    unfold m n
    rw [LinearMap.range_baseChange, LinearMap.range_baseChange, Submodule.range_subtype,
      Submodule.range_subtype, ← LinearMap.ker_baseChange_of_surjective D _ hs,
      ← LinearMap.ker_baseChange_of_surjective D _ ht]
    ext y
    have hc := congr($(g.transition_comp_baseChange) (E.transition.symm y))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at hc
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
      ← Z.transition.map_eq_zero_iff, hc]
  refine ⟨(LinearEquiv.ofInjective _ hm).trans <|
    (E.transition.ofSubmodules _ _ he).trans (LinearEquiv.ofInjective _ hn).symm, ?_⟩
  intro x
  change n.baseChange D _ = E.transition (m.baseChange D x)
  simp only [LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply,
    LinearEquiv.ofSubmodules_apply, LinearEquiv.ofInjective_apply]

variable [Algebra A D] [IsScalarTower A B D] [IsScalarTower A C D]

private theorem both_zero (Z : PatchingData A B C D)
    (hl : Function.Surjective Z.compareLeft) (hr : Function.Surjective Z.compareRight)
    (hz : ∀ z : Z.sections, z.val.1 = 0 ∧ z.val.2 = 0) :
    (∀ x : Z.left, x = 0) ∧ (∀ y : Z.right, y = 0) := by
  constructor
  · intro x
    obtain ⟨t, rfl⟩ := hl x
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, ha, hb, zero_add]
    | tmul b z => rw [compareLeft_tmul, (hz z).1, smul_zero]
  · intro y
    obtain ⟨t, rfl⟩ := hr y
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, ha, hb, zero_add]
    | tmul b z => rw [compareRight_tmul, (hz z).2, smul_zero]

variable [Module.Flat B D] [Module.Flat C D] [IsNoetherianRing B]
  [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B]
  [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C]
  [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] [T2Space D]
  (H : StrictCut (algebraMap A B) (algebraMap A C) (algebraMap B D) (algebraMap C D))
  (hd : DenseRange (algebraMap C D))

include H hd

private theorem bijective_sub {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (Z : PatchingData A B C D) (g : can A B C D N ⟶ Z)
    (hs : Function.Surjective (Hom.left g)) (ht : Function.Surjective (Hom.right g))
    (hi : Function.Injective (homEquiv N Z g)) :
    Function.Bijective (Hom.left g) ∧ Function.Bijective (Hom.right g) ∧
      Function.Surjective (homEquiv N Z g) := by
  obtain ⟨t, ht'⟩ := ker_equiv g hs ht
  let K : PatchingData A B C D := {
    left := LinearMap.ker (Hom.left g)
    right := LinearMap.ker (Hom.right g)
    transition := t }
  let E := can A B C D N
  have hx := exactSquare H.toCut
  have hz (z : K.sections) : z.val.1 = 0 ∧ z.val.2 = 0 := by
    let x : LinearMap.ker (Hom.left g) := z.val.1
    let y : LinearMap.ker (Hom.right g) := z.val.2
    have he : (x.val, y.val) ∈ E.sections := by
      rw [mem_sections_iff]
      have ha : t (1 ⊗ₜ x) = (1 : D) ⊗ₜ[C] y := (K.mem_sections_iff _).mp z.property
      have hb := ht' (1 ⊗ₜ x)
      rw [ha, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at hb
      exact hb.symm
    obtain ⟨n, hn⟩ := (hx.exact_patchingDiagonal_patchingDifference N (x.val, y.val)).mp
      ((mem_sections_can_iff N _).mp he)
    rw [patchingDiagonal_apply] at hn
    have hn' : (1 : B) ⊗ₜ[A] n = x.val := congrArg Prod.fst hn
    have hn'' : (1 : C) ⊗ₜ[A] n = y.val := congrArg Prod.snd hn
    have : n = 0 := by
      apply hi
      rw [map_zero]
      apply Subtype.ext
      rw [homEquiv_apply_coe, hn', hn'']
      exact Prod.ext x.property y.property
    subst n
    exact ⟨Subtype.ext (hn'.symm.trans (tmul_zero _ _)), Subtype.ext
      (hn''.symm.trans (tmul_zero _ _))⟩
  have : Module.Finite B K.left := by
    change Module.Finite B (LinearMap.ker (Hom.left g))
    have : Module.Finite B E.left := inferInstanceAs (Module.Finite B (B ⊗[A] N))
    infer_instance
  obtain ⟨hl, hr⟩ := comparison_surj H hd K
  obtain ⟨hl', hr'⟩ := both_zero K hl hr hz
  have hil : Function.Injective (Hom.left g) :=
    (injective_iff_map_eq_zero _).mpr fun a ha ↦ congrArg Subtype.val
      (hl' (⟨a, ha⟩ : LinearMap.ker (Hom.left g)))
  have hir : Function.Injective (Hom.right g) :=
    (injective_iff_map_eq_zero _).mpr fun a ha ↦ congrArg Subtype.val
      (hr' (⟨a, ha⟩ : LinearMap.ker (Hom.right g)))
  refine ⟨⟨hil, hs⟩, ⟨hir, ht⟩, fun z ↦ ?_⟩
  obtain ⟨x, hx'⟩ := hs z.val.1
  obtain ⟨y, hy'⟩ := ht z.val.2
  have he : (x, y) ∈ E.sections := by
    rw [mem_sections_iff]
    apply (show Function.Injective ((Hom.right g).baseChange D) from
      Module.Flat.lTensor_preserves_injective_linearMap _ hir)
    rw [LinearMap.baseChange_tmul, ← g.comm, hx', hy']
    exact (Z.mem_sections_iff _).mp z.property
  obtain ⟨n, hn⟩ := (hx.exact_patchingDiagonal_patchingDifference N (x, y)).mp
    ((mem_sections_can_iff N _).mp he)
  rw [patchingDiagonal_apply] at hn
  have hn' : (1 : B) ⊗ₜ[A] n = x := congrArg Prod.fst hn
  have hn'' : (1 : C) ⊗ₜ[A] n = y := congrArg Prod.snd hn
  refine ⟨n, Subtype.ext ?_⟩
  rw [homEquiv_apply_coe, hn', hn'', hx', hy']

/-- Effective descent for finite modules along a strict cut of Tate rings.
Only the left corner has to be noetherian. We require flatness of the
two overlap maps and density of the right one. -/
theorem glue_finite (Z : PatchingData A B C D)
    [Module.Finite B Z.left] [Module.Finite C Z.right] :
    Module.Finite A Z.sections ∧ Function.Bijective Z.compareLeft ∧
      Function.Bijective Z.compareRight := by
  have h := exactSquare H.toCut
  obtain ⟨N, hN, hL, hR⟩ := h.exists_fg_surjective_compareLeft_compareRight
    (comparison_surj H hd Z).1
  let g := canMap (N := ↥N) (N' := ↥Z.sections) B C D N.subtype ≫ Z.compareHom
  have hg : homEquiv N Z g = N.subtype := by
    ext n <;> simp [g]
  have : Module.Finite A N := Module.Finite.iff_fg.mpr hN
  have hs : Function.Surjective (Hom.left g) := by simpa [g] using hL
  have ht : Function.Surjective (Hom.right g) := by simpa [g] using hR
  obtain ⟨hu, hv, hw⟩ := bijective_sub H hd Z g hs ht (by rw [hg]; exact N.injective_subtype)
  rw [hg] at hw
  have hfg : Module.Finite A Z.sections := Module.Finite.of_surjective N.subtype hw
  have hu' : Function.Injective (Z.compareLeft ∘ₗ N.subtype.baseChange B) := by
    simpa [g] using hu.injective
  have hv' : Function.Injective (Z.compareRight ∘ₗ N.subtype.baseChange C) := by
    simpa [g] using hv.injective
  obtain ⟨hl, hr⟩ := comparison_surj H hd Z
  refine ⟨hfg, ⟨?_, hl⟩, ⟨?_, hr⟩⟩
  · intro x y e
    obtain ⟨x, rfl⟩ := LinearMap.baseChange_surjective B hw x
    obtain ⟨y, rfl⟩ := LinearMap.baseChange_surjective B hw y
    exact congrArg _ (hu' e)
  · intro x y e
    obtain ⟨x, rfl⟩ := LinearMap.baseChange_surjective C hw x
    obtain ⟨y, rfl⟩ := LinearMap.baseChange_surjective C hw y
    exact congrArg _ (hv' e)

end ScottishTwentyFive.Eventual.Descent
end
