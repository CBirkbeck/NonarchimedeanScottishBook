module
public import LocalPerfectoid.Questions.Q20.TraceDiagonal

/-! # Computing the interpolated trace on geometric points -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity
set_option maxHeartbeats 1600000

open TensorProduct
variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
    (s : Finset (D × D))

variable {S : Type} [CommRing S] [Algebra A S] [Algebra D S] [IsScalarTower A D S]
    {K : Type} [Field K]

theorem off_diagonal (h : Balanced A s) {u v : D →+* K}
    (he : u.comp (algebraMap A D) = v.comp (algebraMap A D))
    (hne : u ≠ v) : (∑ a ∈ s, u a.1 * v a.2) = 0 := by
  let := (v.comp (algebraMap A D)).toAlgebra
  let U : D →ₐ[A] K := {u with commutes' := fun a ↦ DFunLike.congr_fun he a}
  let V : D →ₐ[A] K := {v with commutes' := fun _ ↦ rfl}
  let t := Algebra.TensorProduct.lift U V (fun _ _ ↦ Commute.all _ _)
  obtain ⟨x,hx⟩ : ∃ x, u x ≠ v x := by_contra fun h' ↦ hne (RingHom.ext (by push Not at h'; exact h'))
  apply (mul_left_cancel₀ (sub_ne_zero.mpr hx))
  rw [mul_zero,sub_mul,sub_eq_zero,Finset.mul_sum,Finset.mul_sum]
  have ht₀ (x y : D) : t (x ⊗ₜ[A] y) = u x * v y :=
    Algebra.TensorProduct.lift_tmul U V _ x y
  have ht := congrArg t (h x)
  simp only [map_sum,ht₀,map_mul] at ht
  convert ht using 1
  · simp only [mul_assoc]
  · apply Finset.sum_congr rfl
    intro a _
    change v x * (u a.1 * v a.2) = u a.1 * (v x*v a.2)
    ring

theorem geometric_weight (h : Balanced A s)
    (hS : Subintegral (algebraMap D S)) (u v : S →+* K)
    (he : u.comp (algebraMap A S) = v.comp (algebraMap A S)) (z : S) :
    (∑ a ∈ s, u (algebraMap D S a.1)*v (algebraMap D S a.2))*v z =
    (∑ a ∈ s, u (algebraMap D S a.1)*v (algebraMap D S a.2))*u z := by
  by_cases heq : u.comp (algebraMap D S) = v.comp (algebraMap D S)
  · rw [hS.unique u v (fun x ↦ DFunLike.congr_fun heq x)]
  have hh : (u.comp (algebraMap D S)).comp (algebraMap A D) =
      (v.comp (algebraMap D S)).comp (algebraMap A D) := by
    ext x
    simp only [RingHom.comp_apply,←IsScalarTower.algebraMap_apply]
    exact DFunLike.congr_fun he x
  have hw := off_diagonal s h hh heq
  simp only [RingHom.comp_apply] at hw
  rw [hw,zero_mul,zero_mul]

end ScottishTwenty.Ordinary
end
