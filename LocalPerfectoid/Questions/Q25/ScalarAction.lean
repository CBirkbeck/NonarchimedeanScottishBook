module

public import LocalPerfectoid.Questions.Q25.Extension
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.RingTheory.Affinoid.Integral.Basic

/-! # The Galois action on scalar extension of a stationary system -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Scalar
open Function TauCeti TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (L : Type) [Field L] [Algebra K L]

/-- Extension of the endomorphism by the identity on coefficients. -/
def extend (f : A →ₐ[K] A) : L ⊗[K] A →ₐ[L] L ⊗[K] A :=
  Algebra.TensorProduct.map (AlgHom.id L L) f

theorem extend_finite (f : A →ₐ[K] A) (hf : f.Finite) : (extend L f).Finite := by
  have hi : (AlgHom.id K L).Finite := AlgHom.Finite.of_surjective _ surjective_id
  exact RingHom.Finite.tensorProductMap hi hf

abbrev embed : A →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.includeRight

theorem commutes (f : A →ₐ[K] A) (a : A) :
    embed L (f a) = extend L f (embed L a) := by
  simp only [embed, Algebra.TensorProduct.includeRight_apply, extend,
    Algebra.TensorProduct.map_tmul, map_one]

theorem injective : Injective (embed L (A := A) (K := K)) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective

/-- The action on the scalar factor, over the original field. -/
@[instance_reducible] def action : MulSemiringAction Gal(L / K) (L ⊗[K] A) where
  smul s := Algebra.TensorProduct.map s.toAlgHom (AlgHom.id K A)
  one_smul x := by
    change Algebra.TensorProduct.map (1 : Gal(L / K)).toAlgHom (AlgHom.id K A) x = x
    induction x using TensorProduct.inductionOn with
    | tmul l a => rw [Algebra.TensorProduct.map_tmul]; rfl
    | add x y hx hy => rw [map_add, hx, hy]
  mul_smul s t x := by
    change Algebra.TensorProduct.map (s * t).toAlgHom (AlgHom.id K A) x =
      Algebra.TensorProduct.map s.toAlgHom (AlgHom.id K A)
        (Algebra.TensorProduct.map t.toAlgHom (AlgHom.id K A) x)
    induction x using TensorProduct.inductionOn with
    | tmul l a => simp only [Algebra.TensorProduct.map_tmul]; rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  smul_zero s := map_zero (Algebra.TensorProduct.map s.toAlgHom (AlgHom.id K A))
  smul_add s := map_add (Algebra.TensorProduct.map s.toAlgHom (AlgHom.id K A))
  smul_one s := map_one (Algebra.TensorProduct.map s.toAlgHom (AlgHom.id K A))
  smul_mul s := map_mul (Algebra.TensorProduct.map s.toAlgHom (AlgHom.id K A))

attribute [local instance] action

theorem smul_pure (s : Gal(L / K)) (l : L) (a : A) :
    s • (l ⊗ₜ[K] a) = s l ⊗ₜ[K] a :=
  Algebra.TensorProduct.map_tmul s.toAlgHom (AlgHom.id K A) l a

theorem fixed (a : A) (s : Gal(L / K)) : s • embed L (K := K) a = embed L (K := K) a := by
  rw [embed, Algebra.TensorProduct.includeRight_apply, smul_pure, map_one]

variable [FiniteDimensional K L]

theorem finite : (embed L (A := A) (K := K)).Finite := by
  have h : (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L).Finite :=
    RingHom.finite_algebraMap.mpr inferInstance
  have he : embed L (A := A) (K := K) =
      (Algebra.TensorProduct.comm K A L).toAlgHom.comp Algebra.TensorProduct.includeLeft := by
    ext a
    simp [embed]
  rw [he]
  exact (RingEquiv.finite (Algebra.TensorProduct.comm K A L).toRingEquiv).comp h

variable [IsGalois K L]

/-- Fixed elements are defined over the original field. A trace-one
element replaces division by the group order, even in characteristic p. -/
theorem invariants (x : L ⊗[K] A) (hx : ∀ s : Gal(L / K), s • x = x) :
    ∃ a : A, embed L a = x := by
  have tr (y : L ⊗[K] A) : ∃ a : A, embed L a = ∑ s : Gal(L / K), s • y := by
    induction y using TensorProduct.inductionOn with
    | add u v hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      refine ⟨a + b, ?_⟩
      rw [map_add, ha, hb, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦
        (map_add (Algebra.TensorProduct.map s.toAlgHom (AlgHom.id K A)) u v).symm
    | tmul l a =>
      refine ⟨Algebra.trace K L l • a, ?_⟩
      simp only [embed, Algebra.TensorProduct.includeRight_apply, smul_pure]
      rw [← sum_tmul, ← trace_eq_sum_automorphisms, Algebra.algebraMap_eq_smul_one, smul_tmul]
  obtain ⟨t, ht⟩ := Algebra.trace_surjective K L 1
  obtain ⟨a, ha⟩ := tr ((t ⊗ₜ[K] (1 : A)) * x)
  refine ⟨a, ?_⟩
  have hmul (s : Gal(L / K)) : s • ((t ⊗ₜ[K] (1 : A)) * x) = (s t ⊗ₜ[K] (1 : A)) * x := by
    exact (map_mul (Algebra.TensorProduct.map s.toAlgHom (AlgHom.id K A)) _ _).trans
      (congrArg₂ (· * ·) (smul_pure L s t (1 : A)) (hx s))
  simp only [hmul] at ha
  rw [← Finset.sum_mul, ← sum_tmul, ← trace_eq_sum_automorphisms, ht, map_one,
    ← Algebra.TensorProduct.one_def, one_mul] at ha
  exact ha

end ScottishTwentyFive.Eventual.Scalar
end
