module
public import LocalPerfectoid.Questions.Q20.FlatAt
public import LocalPerfectoid.Questions.Q20.FlatQuotient
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Principal equations on nilpotent base changes -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.FlatAt
open Function TensorProduct

variable {R C T : Type} [CommRing R] [CommRing C] [CommRing T]
    [Algebra R C] [Algebra R T] {π : R}

theorem quotient_regular (hf : FlatAt π C) (r : C) (f : C →ₐ[R] T) (hs : Surjective f)
    (hk : RingHom.ker f.toRingHom = Ideal.span {r})
    (hr : ∀ (E : Type) [CommRing E] [Algebra R E], IsNilpotent (algebraMap R E π) →
      IsRegular ((1 : E) ⊗ₜ[R] r))
    (hu : ∀ (E : Type) [CommRing E] [Algebra R E] [Nontrivial E],
      IsNilpotent (algebraMap R E π) → ¬IsUnit ((1 : E) ⊗ₜ[R] r)) : FlatAt π T := by
  intro D _ _ hD
  have : Module.FaithfullyFlat D (D ⊗[R] C) := hf D hD
  let g : D ⊗[R] C →ₐ[D] D ⊗[R] T :=
    Algebra.TensorProduct.map (AlgHom.id D D) f
  apply flat_quotient ((1 : D) ⊗ₜ[R] r) g
  · exact LinearMap.lTensor_surjective D (show Surjective f.toLinearMap from hs)
  · change RingHom.ker (Algebra.TensorProduct.map (AlgHom.id R D) f :
        D ⊗[R] C →+* D ⊗[R] T) = _
    change RingHom.ker (f : C →+* T) = _ at hk
    rw [Algebra.TensorProduct.lTensor_ker f hs, hk, Ideal.map_span, Set.image_singleton]
    rfl
  · intro E _ _
    let : Algebra R E := ((algebraMap D E).comp (algebraMap R D)).toAlgebra
    have : IsScalarTower R D E := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    let e := Algebra.TensorProduct.cancelBaseChange R D E E C
    apply (Commute.isRegular_iff (fun b ↦ Commute.all _ b)).mpr
    intro x y h
    apply e.injective
    apply (hr E (hD.map (algebraMap D E))).left
    dsimp only at h ⊢
    have hh := congrArg e h
    rwa [map_mul, map_mul, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul] at hh
  · intro E _ _ _ h
    let : Algebra R E := ((algebraMap D E).comp (algebraMap R D)).toAlgebra
    have : IsScalarTower R D E := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    let e := Algebra.TensorProduct.cancelBaseChange R D E E C
    apply hu E (hD.map (algebraMap D E))
    have hh := h.map e
    rwa [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul] at hh

end ScottishTwenty.Purity.FlatAt
end
