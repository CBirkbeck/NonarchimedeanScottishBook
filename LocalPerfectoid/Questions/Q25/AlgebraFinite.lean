module
public import LocalPerfectoid.Questions.Q25.LaurentFinite

/-! # Gluing finite algebras over an effective square -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Descent
open TauCeti TensorProduct

set_option maxHeartbeats 2300000

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D]
    [Algebra A D] [IsScalarTower A B D] [IsScalarTower A C D]

theorem Effective.patch
    (h : Effective (algebraMap A B) (algebraMap A C) (algebraMap B D) (algebraMap C D))
    (Z : PatchingData A B C D) [Module.Finite B Z.left] [Module.Finite C Z.right] :
    Module.Finite A Z.sections ∧ Function.Bijective Z.compareLeft ∧
      Function.Bijective Z.compareRight := by
  exact h inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance rfl rfl rfl rfl Z inferInstance inferInstance

variable {U V W : Type} [CommRing U] [CommRing V] [CommRing W]
    [Algebra A U] [Algebra A V] [Algebra B U] [Algebra C V]
    [IsScalarTower A B U] [IsScalarTower A C V]
    [Algebra B W] [Algebra C W] [Algebra D W]
    [IsScalarTower B D W] [IsScalarTower C D W]

variable (A D) in
/-- The actual pullback subalgebra, prior to choosing a topology. -/
def joined (m : U →ₐ[B] W) (n : V →ₐ[C] W) : Subalgebra A (U × V) where
  carrier := {x | m x.1 = n x.2}
  add_mem' := by
    intro x y hx hy
    exact (map_add m x.1 y.1).trans ((congrArg₂ (·+·) hx hy).trans (map_add n x.2 y.2).symm)
  mul_mem' := by
    intro x y hx hy
    exact (map_mul m x.1 y.1).trans ((congrArg₂ (·*·) hx hy).trans (map_mul n x.2 y.2).symm)
  algebraMap_mem' a := by
    change m (algebraMap A U a) = n (algebraMap A V a)
    rw [IsScalarTower.algebraMap_apply A B U,IsScalarTower.algebraMap_apply A C V,
      m.commutes,n.commutes,IsScalarTower.algebraMap_apply B D W,
      IsScalarTower.algebraMap_apply C D W,←IsScalarTower.algebraMap_apply A B D,
      ←IsScalarTower.algebraMap_apply A C D]

variable (m : U →ₐ[B] W) (n : V →ₐ[C] W)
    (hm : Function.Bijective (m.toLinearMap.liftBaseChange D))
    (hn : Function.Bijective (n.toLinearMap.liftBaseChange D))

include hm hn in
/-- The glued algebra is finite over the base, and extending scalars
recovers precisely the two prescribed algebra maps. -/
theorem Effective.join [Module.Finite B U] [Module.Finite C V]
    (h : Effective (algebraMap A B) (algebraMap A C) (algebraMap B D) (algebraMap C D)) :
    let S := joined A D m n
    Module.Finite A ↥S ∧
      Function.Bijective (((LinearMap.fst A U V).comp S.toSubmodule.subtype).liftBaseChange B) ∧
      Function.Bijective (((LinearMap.snd A U V).comp S.toSubmodule.subtype).liftBaseChange C) := by
  let Z : PatchingData A B C D := {
    left := U
    right := V
    transition := (LinearEquiv.ofBijective _ hm).trans (LinearEquiv.ofBijective _ hn).symm }
  have he : (joined A D m n).toSubmodule = Z.sections := by
    ext x
    rw [Z.mem_sections_iff]
    change (m x.1 = n x.2) ↔ (LinearEquiv.ofBijective _ hn).symm
      (m.toLinearMap.liftBaseChange D (1 ⊗ₜ x.1)) = 1 ⊗ₜ x.2
    rw [LinearEquiv.symm_apply_eq]
    simp
  obtain ⟨hfin,hl,hr⟩ := h.patch Z
  change Module.Finite A (joined A D m n).toSubmodule ∧ _
  rw [he]
  have el : ((LinearMap.fst A U V).comp Z.sections.subtype).liftBaseChange B = Z.compareLeft := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | tmul b z =>
      rw [PatchingData.compareLeft_tmul,LinearMap.liftBaseChange_tmul]
      rfl
  have er : ((LinearMap.snd A U V).comp Z.sections.subtype).liftBaseChange C = Z.compareRight := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | tmul c z =>
      rw [PatchingData.compareRight_tmul,LinearMap.liftBaseChange_tmul]
      rfl
  rw [el,er]
  exact ⟨hfin,hl,hr⟩

end ScottishTwentyFive.Eventual.Descent
end
