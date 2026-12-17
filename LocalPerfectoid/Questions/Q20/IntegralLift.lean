module
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Smooth.IntegralClosure

/-! # Lifting a square-cube pair to the integral closure -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TensorProduct

variable {A B K : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
    [CommRing K] [Algebra A K]

/-- Étale base change commutes with integral closure. A square relation supplies
integrality, and flatness preserves both prescribed equations. -/
theorem lift_integral (z : K ⊗[A] B) (a b : B)
    (hz : z ^ 2 = (1 : K) ⊗ₜ[A] a) (hz' : z ^ 3 = (1 : K) ⊗ₜ[A] b) :
    ∃ y : (integralClosure A K) ⊗[A] B,
      Algebra.TensorProduct.map (integralClosure A K).val (AlgHom.id A B) y = z ∧
      y ^ 2 = (1 : integralClosure A K) ⊗ₜ[A] a ∧
      y ^ 3 = (1 : integralClosure A K) ⊗ₜ[A] b := by
  let e := Algebra.TensorProduct.comm A K B
  have hi : IsIntegral B (e z) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [← map_pow, hz]
    exact isIntegral_algebraMap (R := B) (A := B ⊗[A] K) (x := a)
  obtain ⟨x, hx⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := A) (S := B) (B := K)).2 ⟨e z, hi⟩
  have hx' : Algebra.TensorProduct.map (AlgHom.id A B) (integralClosure A K).val x = e z :=
    congrArg Subtype.val hx
  let f := Algebra.TensorProduct.map (integralClosure A K).val (AlgHom.id A B)
  let y := Algebra.TensorProduct.comm A B (integralClosure A K) x
  have hy : f y = z := by
    apply e.injective
    rw [← hx']
    unfold y e f
    clear hx hx'
    induction x with
    | tmul x y => simp
    | add x y h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, map_add]
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B)
      (integralClosure A K).val.toLinearMap Subtype.val_injective
  refine ⟨y, hy, hf ?_, hf ?_⟩
  · rw [map_pow, hy, hz]
    simp [f]
  · rw [map_pow, hy, hz']
    simp [f]

end ScottishTwenty.Content
end
