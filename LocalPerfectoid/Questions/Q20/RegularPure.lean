module
public import LocalPerfectoid.Questions.Q20.FlatModule
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # A nonzerodivisor after tensoring over an adically flat algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TensorProduct Function
open scoped nonZeroDivisors

variable {R C : Type} [CommRing R] [CommRing C] [Algebra R C] {π : R}
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The image of scalar multiplication by a single element. -/
def multiples (π : R) (M : Type) [AddCommGroup M] [Module R M] : Submodule R M :=
  LinearMap.range (π • LinearMap.id : M →ₗ[R] M)

lemma multiples_mem {x : M} : x ∈ multiples π M ↔ ∃ y, π • y = x := Iff.rfl

private lemma quotient_killed (x : M ⧸ multiples π M) : π • x = 0 := by
  obtain ⟨x, rfl⟩ := (multiples π M).mkQ_surjective x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact multiples_mem.mpr ⟨x, rfl⟩

private lemma kernel_modulo (f : N →ₗ[R] M) (hr : IsSMulRegular M π)
    (hf : FlatAt π C) (z : LinearMap.ker f ⊗[R] C)
    (hz : ∃ y, π • y = (LinearMap.ker f).subtype.rTensor C z) :
    ∃ w, π • w = z := by
  let K := LinearMap.ker f
  let k := multiples π K
  let m := multiples π N
  let i := K.subtype
  have h : k ≤ m.comap i := by
    intro x hx
    obtain ⟨y, rfl⟩ := multiples_mem.mp hx
    exact multiples_mem.mpr ⟨i y, (map_smul i _ _).symm⟩
  let g : K ⧸ k →ₗ[R] N ⧸ m := k.mapQ m i h
  have gq (x : K) : g (k.mkQ x) = m.mkQ (i x) := rfl
  have hg : Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := k.mkQ_surjective x
    rw [gq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨y, hy⟩ := multiples_mem.mp hx
    have hy' : y ∈ K := by
      apply LinearMap.mem_ker.mpr
      apply (isSMulRegular_iff_right_eq_zero_of_smul.mp hr)
      rw [← map_smul, hy]
      exact x.property
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact multiples_mem.mpr ⟨⟨y, hy'⟩, Subtype.ext hy⟩
  have hginj := hf.injective_of_target
    ⟨1, fun x ↦ by rw [pow_one]; exact quotient_killed x⟩ g hg
  have hz' : k.mkQ.rTensor C z = 0 := by
    apply hginj
    have comm : g.comp k.mkQ = m.mkQ.comp i := LinearMap.ext gq
    obtain ⟨y, hy⟩ := hz
    change π • y = i.rTensor C z at hy
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, comm,
      LinearMap.rTensor_comp, LinearMap.comp_apply, ← hy, map_smul]
    clear hy
    induction y with
    | tmul n c =>
      rw [LinearMap.rTensor_tmul, smul_tmul', quotient_killed, zero_tmul]
    | add x y hx hy => rw [map_add, smul_add, hx, hy, add_zero]
  have he : Exact (π • LinearMap.id : K →ₗ[R] K) k.mkQ := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  obtain ⟨w, hw⟩ := (rTensor_exact C he k.mkQ_surjective z).mp hz'
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at hw
  exact ⟨w, hw⟩

private theorem regular_quotient (hf : FlatAt π C) (hc : IsSMulRegular C π)
    (hm : IsSMulRegular M π) [Module.Flat R N] (f : N →ₗ[R] M) (hs : Surjective f) : IsSMulRegular
      (M ⊗[R] C) π := by
  have reg : IsSMulRegular (N ⊗[R] C) π := by
    have hi : Injective (π • LinearMap.id : C →ₗ[R] C) := hc
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := N) _ hi
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id] at h
    exact h
  have he := rTensor_exact C (LinearMap.exact_subtype_ker_map f) hs
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective C hs x
  obtain ⟨z, hz⟩ := (he (π • y)).mp (by rwa [map_smul])
  obtain ⟨w, rfl⟩ := kernel_modulo f hm hf z ⟨y, hz.symm⟩
  rw [map_smul] at hz
  exact (he y).mpr ⟨w, reg hz⟩

theorem regular_tensor_module (hf : FlatAt π C) (hc : IsSMulRegular C π)
    (hm : IsSMulRegular M π) : IsSMulRegular (M ⊗[R] C) π := by
  exact regular_quotient hf hc hm _ (Finsupp.linearCombination_id_surjective R M)

theorem tensor_regular (hf : FlatAt π C) (hc : algebraMap R C π ∈ C⁰)
    {T : Type} [CommRing T] [Algebra R T] (ht : algebraMap R T π ∈ T⁰) :
    algebraMap R (T ⊗[R] C) π ∈ (T ⊗[R] C)⁰ := by
  have reg {B : Type} [CommRing B] [Algebra R B] (h : algebraMap R B π ∈ B⁰) :
      IsSMulRegular B π := by
    intro x y e
    simp only [Algebra.smul_def] at e
    exact (isRegular_iff_mem_nonZeroDivisors.mpr h).1 e
  have hr := regular_tensor_module hf (reg hc) (reg ht)
  apply isRegular_iff_mem_nonZeroDivisors.mp
  have h : IsLeftRegular (algebraMap R (T ⊗[R] C) π) := by
    intro x y e
    apply hr
    simpa only [Algebra.smul_def] using e
  exact ⟨h, h.right_of_commute (fun _ ↦ mul_comm _ _)⟩

end ScottishTwenty.Purity
end
