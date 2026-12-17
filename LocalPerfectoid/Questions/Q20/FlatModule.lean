module
public import LocalPerfectoid.Questions.Q20.FlatAt
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Faithful flatness tests on modules killed by powers of a parameter -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.FlatAt
open TensorProduct Function

variable {R C M N : Type} [CommRing R] [CommRing C] [Algebra R C] {π : R}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (hf : FlatAt π C)

include hf

lemma quotient (n : ℕ) :
    let Q := R ⧸ Ideal.span {π ^ n}
    Module.FaithfullyFlat Q (Q ⊗[R] C) := by
  apply hf
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Purity on arbitrary modules annihilated by a fixed power of π. -/
theorem pure (hM : ∃ n : ℕ, ∀ x : M, π ^ n • x = 0) :
    Injective (fun x : M ↦ x ⊗ₜ[R] (1 : C)) := by
  obtain ⟨n, hm⟩ := hM
  let Q := R ⧸ Ideal.span {π ^ n}
  have h : Module.IsTorsionBy R M (π ^ n) := hm
  let : Module Q M := h.module
  have : IsScalarTower R Q M := by
    constructor
    intro a b x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact mul_smul a b x
  have : Module.FaithfullyFlat Q (Q ⊗[R] C) := hf.quotient n
  intro x y e
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := Q) (B := Q ⊗[R] C) M
  apply (TensorProduct.comm Q (Q ⊗[R] C) M).injective
  apply (AlgebraTensorModule.cancelBaseChange R Q Q M C).injective
  simpa only [mk_apply, comm_tmul, Algebra.TensorProduct.one_def,
    AlgebraTensorModule.cancelBaseChange_tmul, one_smul] using e

/-- Flatness on injections into any module of bounded π-power torsion. -/
theorem injective_of_target (hN : ∃ n : ℕ, ∀ x : N, π ^ n • x = 0)
    (f : M →ₗ[R] N) (hinj : Injective f) : Injective (f.rTensor C) := by
  obtain ⟨n, hn⟩ := hN
  let Q := R ⧸ Ideal.span {π ^ n}
  have h : Module.IsTorsionBy R M (π ^ n) :=
    fun x ↦ hinj (by rw [map_smul, hn, map_zero])
  have k : Module.IsTorsionBy R N (π ^ n) := hn
  let : Module Q M := h.module
  let : Module Q N := k.module
  have : IsScalarTower R Q M := by
    constructor
    intro a b x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact mul_smul a b x
  have : IsScalarTower R Q N := by
    constructor
    intro a b x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact mul_smul a b x
  have : Module.FaithfullyFlat Q (Q ⊗[R] C) := hf.quotient n
  let g : M →ₗ[Q] N :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun b x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact map_smul f b x }
  let u := (AlgebraTensorModule.cancelBaseChange R Q Q M C).symm
  let v := (AlgebraTensorModule.cancelBaseChange R Q Q N C).symm
  have comm (x : M ⊗[R] C) : g.rTensor (Q ⊗[R] C) (u x) = v (f.rTensor C x) := by
    induction x with
    | tmul m c => rfl
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  intro x y e
  apply u.injective
  apply Module.Flat.rTensor_preserves_injective_linearMap g (show Injective g from hinj)
  rw [comm, comm, e]

theorem injective (_hM : ∃ n : ℕ, ∀ x : M, π ^ n • x = 0)
    (hN : ∃ n : ℕ, ∀ x : N, π ^ n • x = 0)
    (f : M →ₗ[R] N) (hinj : Injective f) :
    Injective (f.rTensor C) :=
  hf.injective_of_target hN f hinj

end ScottishTwenty.Purity.FlatAt
end
