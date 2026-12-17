module

public import Mathlib.Topology.Algebra.UniformRing

/-! # Strict multiplication and completion -/

@[expose] public section
namespace ScottishTwentyOne.TameRoot

open Topology UniformSpace

/-- If multiplication by the branch parameter induces the original topology,
its continuous extension to the separated completion induces that topology too. -/
theorem complete_inducing {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] (z : R) (h : IsInducing (fun x ↦ z * x)) :
    IsInducing (fun y : Completion R ↦ (↑z : Completion R) * y) := by
  have h₀ : IsUniformInducing (AddMonoidHom.mulLeft z) :=
    AddMonoidHom.isUniformInducing_of_isInducing h
  let f : R → Completion R := fun x ↦ ↑(z * x)
  have hf : IsUniformInducing f := (Completion.isUniformInducing_coe _).comp h₀
  have eq : Completion.extension f = (fun y : Completion R ↦ (↑z : Completion R) * y) := by
    funext y
    induction y using Completion.induction_on with
    | hp => exact isClosed_eq Completion.continuous_extension (continuous_const.mul continuous_id)
    | ih x => rw [Completion.extension_coe hf.uniformContinuous]; exact Completion.coe_mul z x
  rw [← eq]
  exact (Completion.isUniformInducing_extension hf).isInducing

end ScottishTwentyOne.TameRoot
