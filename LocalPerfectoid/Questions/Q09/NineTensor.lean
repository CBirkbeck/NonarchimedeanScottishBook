module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The finite étale change of scalars for Problem 9

Complexification is finite étale over any real algebra. After mapping the
coefficient ring into a complex algebra, this produces in the source of
the induced map a lift of each complex linear combination of coefficients.
We use only the special case of a combination of two coefficients.
-/

@[expose] public section

namespace ScottishNine
noncomputable section

open scoped TensorProduct

private theorem tensor_lift {A D : Type} [CommRing A] [CommRing D]
    (i : ℝ →+* A) (u : A →+* D) (v : ℂ →+* D)
    (h : ∀ c : ℝ, u (i c) = v (c : ℂ)) (r t : A) (a b : ℂ) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B),
      Module.Finite A B ∧ Module.Free A B ∧ Algebra.Etale A B ∧
      ∃ (s : B) (φ : B →+* D), (∀ z : A, φ (algebraMap A B z) = u z) ∧
        φ s = u r * v a + u t * v b := by
  let : Module.Finite ℝ ℂ := Module.Finite.of_basis Complex.basisOneI
  let : Algebra.Etale ℝ ℂ :=
    { formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
      finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  let : Algebra ℝ A := i.toAlgebra
  let : Algebra ℝ D := (u.comp i).toAlgebra
  let U : A →ₐ[ℝ] D := { u with commutes' := fun _ => rfl }
  let V : ℂ →ₐ[ℝ] D := { v with commutes' := fun c => (h c).symm }
  let F : A ⊗[ℝ] ℂ →ₐ[ℝ] D :=
    Algebra.TensorProduct.lift U V (fun _ _ => Commute.all _ _)
  have hF (z : A) (c : ℂ) : F (z ⊗ₜ[ℝ] c) = u z * v c :=
    Algebra.TensorProduct.lift_tmul U V _ z c
  refine ⟨A ⊗[ℝ] ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    r ⊗ₜ[ℝ] a + t ⊗ₜ[ℝ] b, F.toRingHom, ?_, ?_⟩
  · intro z
    change F (z ⊗ₜ[ℝ] (1 : ℂ)) = u z
    rw [hF, map_one, mul_one]
  · change F (r ⊗ₜ[ℝ] a + t ⊗ₜ[ℝ] b) = _
    rw [map_add, hF, hF]

variable {R S N : Type} [CommRing R] [CommRing S] [AddCommGroup N]
  [Module S N] [Module R N] [Module Sᵐᵒᵖ N] [Module Rᵐᵒᵖ N]
  [IsCentralScalar S N] [IsCentralScalar R N]

private def sq_apply (f : R →+* S) (hsmul : ∀ r : R, ∀ n : N, r • n = f r • n) :
    TrivSqZeroExt R N →+* TrivSqZeroExt S N where
  toFun z := (f z.fst, z.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero f) rfl
  map_one' := TrivSqZeroExt.ext (map_one f) rfl
  map_add' z w := TrivSqZeroExt.ext (map_add f z.fst w.fst) rfl
  map_mul' z w := by
    refine TrivSqZeroExt.ext (map_mul f z.fst w.fst) ?_
    change z.fst • w.snd + MulOpposite.op w.fst • z.snd =
      f z.fst • w.snd + MulOpposite.op (f w.fst) • z.snd
    rw [op_smul_eq_smul, op_smul_eq_smul, hsmul, hsmul]

/-- Complexification lifts the chosen denominator, while the comparison
homomorphism still induces the identity on the square-zero module. -/
theorem exists_tensor_model [Algebra ℝ R] [Algebra ℂ S] (f : R →+* S) (x : S)
    (hf : ∀ a : ℝ, f (algebraMap ℝ R a) = algebraMap ℂ S (a : ℂ))
    (hx : ∃ (r t : R) (a b : ℂ), x = a • f r + b • f t)
    (hsmul : ∀ r : R, ∀ n : N, r • n = f r • n) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (TrivSqZeroExt R N) B),
      Module.Finite (TrivSqZeroExt R N) B ∧ Module.Free (TrivSqZeroExt R N) B ∧
        Algebra.Etale (TrivSqZeroExt R N) B ∧
      ∃ (s : B) (φ : B →+* TrivSqZeroExt S N),
        (∀ z : TrivSqZeroExt R N,
          (φ (algebraMap (TrivSqZeroExt R N) B z)).fst = f z.fst ∧
          (φ (algebraMap (TrivSqZeroExt R N) B z)).snd = z.snd) ∧
        φ s = TrivSqZeroExt.inl x := by
  obtain ⟨r, t, a, b, hx⟩ := hx
  let i := (TrivSqZeroExt.inlHom R N).comp (algebraMap ℝ R)
  let v := (TrivSqZeroExt.inlHom S N).comp (algebraMap ℂ S)
  have h (c : ℝ) : sq_apply f hsmul (i c) = v (c : ℂ) :=
    TrivSqZeroExt.ext (hf c) rfl
  obtain ⟨B, ring, alg, hfin, hfree, het, s, φ, hφ, hs⟩ :=
    tensor_lift i (sq_apply f hsmul) v h (TrivSqZeroExt.inl r) (TrivSqZeroExt.inl t) a b
  refine ⟨B, ring, alg, hfin, hfree, het, s, φ, ?_, ?_⟩
  · intro z
    rw [hφ]
    exact ⟨rfl, rfl⟩
  · rw [hs, hx, Algebra.smul_def, Algebra.smul_def, TrivSqZeroExt.inl_add,
      mul_comm (algebraMap ℂ S a), mul_comm (algebraMap ℂ S b),
      TrivSqZeroExt.inl_mul, TrivSqZeroExt.inl_mul]
    rfl

end
end ScottishNine
