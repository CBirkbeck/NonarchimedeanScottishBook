module
public import LocalPerfectoid.Questions.Q20.SwanGeneral

/-! # Contraction of a tensor on the diagonal with the trace -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity

open TensorProduct
variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
    (s : Finset (D × D))

/-- We retain the actual finite sum to evaluate it with different scalar maps. -/
def Balanced (A : Type) [CommRing A] [Algebra A D] (s : Finset (D × D)) : Prop :=
  ∀ x : D, (∑ a ∈ s, (x * a.1) ⊗ₜ[A] a.2) = ∑ a ∈ s, a.1 ⊗ₜ[A] (x * a.2)

theorem balanced_sum (e : D ⊗[A] D)
    (he : ∀ x : D, (x ⊗ₜ[A] 1) * e = (1 ⊗ₜ[A] x) * e) :
    ∃ s : Finset (D × D), Balanced A s ∧ (∑ a ∈ s, a.1 * a.2) = LinearMap.mul' A D e := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset e
  refine ⟨s, fun x ↦ ?_, by rw [map_sum]; simp only [LinearMap.mul'_apply]⟩
  simpa only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul] using he x

theorem contract (h : Balanced A s) (x : D) (l : D →ₗ[A] A) :
    (∑ a ∈ s, l (x * a.2) • a.1) = x * ∑ a ∈ s, l a.2 • a.1 := by
  let t := ((Algebra.linearMap A D).comp l).liftBaseChange D
  have he := congrArg t (h x).symm
  simp only [t, map_sum, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
    Algebra.linearMap_apply, smul_eq_mul] at he
  simp only [Finset.mul_sum, Algebra.smul_def]
  convert he using 1
  · apply Finset.sum_congr rfl
    intro _ _
    ring
  · apply Finset.sum_congr rfl
    intro _ _
    ring

variable [Module.Finite A D] [Module.Free A D]

/-- The trace contraction equals multiplication, without separability. -/
theorem contract_trace (h : Balanced A s) :
    (∑ a ∈ s, Algebra.trace A D a.2 • a.1) = ∑ a ∈ s, a.1 * a.2 := by
  classical
  let b := Module.Free.chooseBasis A D
  have ht (x : D) : Algebra.trace A D x = ∑ i, b.coord i (b i * x) := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, mul_comm (b i)]
    rfl
  simp_rw [ht, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp_rw [contract s h]
  simp only [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← smul_mul_assoc]
  rw [← Finset.sum_mul, mul_comm a.1]
  exact congrArg (· * a.1) (b.sum_repr a.2)

end ScottishTwenty.Ordinary
end
