module
public import LocalPerfectoid.Questions.Q20.TracePoints

/-! # Interpolating the trace on the seminormalization -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity

open TensorProduct
variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
    (s : Finset (D × D))

variable {S : Type} [CommRing S] [Algebra A S] [Algebra D S] [IsScalarTower A D S]
    (τ : S →ₗ[A] A)
local notation "j" => algebraMap D S

def interpolate : S →ₗ[A] D :=
  ∑ a ∈ s, ((τ.comp (LinearMap.mulLeft A (j a.2))).smulRight a.1)

omit [IsScalarTower A D S] in
theorem interpolate_apply (x : S) :
    interpolate s τ x = ∑ a ∈ s, τ (j a.2 * x) • a.1 := by
  simp only [interpolate, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]

lemma interpolate_mul (h : Balanced A s) (d : D) (x : S) :
    interpolate s τ (j d * x) = d * interpolate s τ x := by
  let l : D →ₗ[A] A := (τ.comp (LinearMap.mulRight A x)).comp
    (IsScalarTower.toAlgHom A D S).toLinearMap
  rw [interpolate_apply, interpolate_apply]
  convert contract s h d l using 1
  apply Finset.sum_congr rfl
  intro a _
  change _ = τ (j (d * a.2) * x) • a.1
  rw [map_mul (j), mul_left_comm, mul_assoc]
  rfl

omit [IsScalarTower A D S] in
theorem interpolate_one [Module.Finite A D] [Module.Free A D] (h : Balanced A s)
    (ht : ∀ x : D, τ (j x) = Algebra.trace A D x) :
    interpolate s τ 1 = ∑ a ∈ s, a.1 * a.2 := by
  rw [interpolate_apply]
  simp_rw [mul_one, ht]
  exact contract_trace s h

variable (hS : Subintegral (algebraMap D S))
    (hτ : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : A →+* K),
      ∃ u : Fin (Module.finrank A D) → (S →+* K),
        (∀ i, (u i).comp (algebraMap A S) = f) ∧ (∀ x : S, f (τ x) = ∑ i, u i x))

include hτ hS in
theorem evaluate_interp (h : Balanced A s) {K : Type} [Field K] [IsAlgClosed K]
    (f : S →+* K) (x : S) :
    f (j (interpolate s τ x)) = f (j (interpolate s τ 1)) * f x := by
  let g := f.comp (algebraMap A S)
  obtain ⟨u, hu, hv⟩ := hτ K g
  have eval (z : S) : f (j (interpolate s τ z)) =
      ∑ i, (∑ a ∈ s, f (j a.1) * u i (j a.2)) * u i z := by
    rw [interpolate_apply, map_sum, map_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply,
      show f (algebraMap A S _) = _ from hv (j a.2 * z), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]
    ring
  rw [eval, eval, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_one, mul_one]
  exact geometric_weight s h hS f (u i) (hu i).symm x

include hτ hS in
theorem interp_image [IsReduced S] (h : Balanced A s) (x : S) :
    j (interpolate s τ x) = j (interpolate s τ 1) * x := by
  apply SwanAscent.faithful
  funext q
  have := q.property
  let K := AlgebraicClosure q.val.ResidueField
  let r := algebraMap q.val.ResidueField K
  apply (algebraMap q.val.ResidueField K).injective
  let f := r.comp (algebraMap S q.val.ResidueField)
  change f (j (interpolate s τ x)) = f (j (interpolate s τ 1) * x)
  rw [map_mul f, evaluate_interp s τ hS hτ h]

include hτ hS in
theorem interp_product [IsReduced S] (h : Balanced A s) (x y : S) :
    interpolate s τ x * interpolate s τ y = interpolate s τ 1 * interpolate s τ (x * y) := by
  rw [← interpolate_mul s τ h, interp_image s τ hS hτ h, mul_assoc, interpolate_mul s τ h]

end ScottishTwenty.Ordinary
end
