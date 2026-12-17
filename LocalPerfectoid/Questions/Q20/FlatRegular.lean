module
public import LocalPerfectoid.Questions.Q20.FlatTower
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # Regularity and nonunits under polynomial extension and nilpotent perturbation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.FlatAt
open TensorProduct Polynomial

variable {R M E : Type} [CommRing R] [CommRing M] [CommRing E] [Algebra R M] {π : R}

theorem polynomial (hf : FlatAt π M) : FlatAt π M[X] :=
  hf.trans (free_injective _ (C_injective (R := M)))

theorem regular_sub_nil {x z : M} (hx : IsRegular x) (hz : IsNilpotent z) :
    IsRegular (x - z) := by
  apply (Commute.isRegular_iff (fun b ↦ Commute.all _ b)).mpr
  intro a b h
  dsimp only at h
  have he : x * (a - b) = z * (a - b) := by
    apply sub_eq_zero.mp
    rw [← sub_mul, mul_sub, h, sub_self]
  have hm (m : ℕ) : x ^ m * (a - b) = z ^ m * (a - b) := by
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih =>
      rw [pow_succ, mul_assoc, he, mul_left_comm, ih, ← mul_assoc, ← pow_succ']
  obtain ⟨n, hn⟩ := hz
  apply sub_eq_zero.mp
  apply (hx.pow n).left
  dsimp only
  rw [hm, hn, zero_mul, mul_zero]

theorem nonunit_sub_nil {x z : M} (hx : ¬IsUnit x) (hz : IsNilpotent z) :
    ¬IsUnit (x - z) := by
  intro hu
  exact hx (by simpa only [sub_add_cancel] using
    hz.isUnit_add_left_of_commute hu (Commute.all _ _))

variable [Algebra R E]

theorem regular_tensor_C {r : M} (h : IsRegular ((1 : E) ⊗ₜ[R] r)) :
    IsRegular ((1 : E) ⊗ₜ[R] (C r)) := by
  let e := (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[R] E)
    (polyEquivTensor R M)).trans ((Algebra.TensorProduct.assoc R R R E M R[X]).symm.trans
    (polyEquivTensor R (E ⊗[R] M)).symm)
  have he : e ((1 : E) ⊗ₜ[R] C r) = C ((1 : E) ⊗ₜ[R] r) := by
    have hp : polyEquivTensor R M (C r) = r ⊗ₜ[R] (1 : R[X]) :=
      (polyEquivTensor' R M).commutes r
    change (polyEquivTensor R (E ⊗[R] M)).symm ((Algebra.TensorProduct.assoc R R R E M R[X]).symm
      ((1 : E) ⊗ₜ[R] polyEquivTensor R M (C r))) = _
    simp only [hp,
      Algebra.TensorProduct.assoc_symm_tmul, polyEquivTensor_symm_apply_tmul_eq_smul,
      Polynomial.map_one, smul_eq_C_mul, mul_one]
  apply (Commute.isRegular_iff (fun b ↦ Commute.all _ b)).mpr
  intro a b hab
  dsimp only at hab
  have hh := congrArg e hab
  rw [map_mul, map_mul, he] at hh
  apply e.injective
  ext n
  apply h.left
  simpa only [coeff_C_mul] using congrArg (fun P : (E ⊗[R] M)[X] ↦ P.coeff n) hh

theorem nonunit_tensor_C {r : M} (h : ¬IsUnit ((1 : E) ⊗ₜ[R] r)) :
    ¬IsUnit ((1 : E) ⊗ₜ[R] (C r)) := by
  intro hu
  let e := Algebra.TensorProduct.map (AlgHom.id R E)
    ((aeval (0 : M) : M[X] →ₐ[M] M).restrictScalars R)
  apply h
  have hh := hu.map e
  simpa only [e, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.restrictScalars_apply,
    aeval_C, show algebraMap M M r = r from rfl] using hh

end ScottishTwenty.Purity.FlatAt
end
