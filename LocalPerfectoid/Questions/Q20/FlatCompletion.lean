module
public import LocalPerfectoid.Questions.Q20.FlatTower
public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.RingTheory.AdicCompletion.Algebra

/-! # Testing on the powers of the parameter and completing a cover -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.FlatAt
open TensorProduct

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {π : R}

/-- It suffices to test the canonical nilpotent thickenings. -/
theorem of_mod (h : ∀ n : ℕ, let Q := R ⧸ (Ideal.span {π}) ^ n
    Module.FaithfullyFlat Q (Q ⊗[R] S)) : FlatAt π S := by
  intro D _ _ hd
  obtain ⟨n, hn⟩ := hd
  let I := (Ideal.span {π}) ^ n
  let Q := R ⧸ I
  have hk : I ≤ RingHom.ker (algebraMap R D) := by
    rw [show I = _ from (Ideal.span_singleton_pow π n), Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker, map_pow, hn]
  let : Algebra Q D := (Ideal.Quotient.lift I (algebraMap R D) fun _ hx ↦ hk hx).toAlgebra
  have : IsScalarTower R Q D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.FaithfullyFlat Q (Q ⊗[R] S) := h n
  exact Module.FaithfullyFlat.of_linearEquiv _ _
    (Algebra.TensorProduct.cancelBaseChange R Q D D S).symm.toLinearEquiv

theorem adic (π : R) : FlatAt π (AdicCompletion (Ideal.span {π}) R) := by
  apply of_mod
  intro n
  let I := Ideal.span {π}
  let Q := R ⧸ I ^ n
  let T := AdicCompletion I R
  let e := AdicCompletion.quotientMapPowAlgEquiv (I := I) (Submodule.fg_span_singleton π) n
  let f : (T ⧸ (I ^ n).map (algebraMap R T)) ≃ₐ[Q] Q :=
    AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective e
  exact Module.FaithfullyFlat.of_linearEquiv _ _
    (((Algebra.TensorProduct.quotIdealMapEquivQuotTensor T (I ^ n)).symm.trans f).toLinearEquiv)

/-- Completion of a cover in the extended ideal remains a cover. -/
theorem completion (hf : FlatAt π S) :
    FlatAt π (AdicCompletion (Ideal.span {algebraMap R S π}) S) := by
  have : IsScalarTower R S (AdicCompletion (Ideal.span {algebraMap R S π}) S) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact hf.trans (adic _)

end ScottishTwenty.Purity.FlatAt
end
