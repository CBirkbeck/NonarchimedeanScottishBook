module

public import LocalPerfectoid.Questions.Q25.ScalarAction

/-! # Descent along a Galois tower of scalar extensions

For a tower K ⊆ M ⊆ L with L/M Galois, we work over K throughout.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual.Scalar

open Function TensorProduct
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (M L : Type) [Field M] [Field L] [Algebra K M] [Algebra K L]
    [Algebra M L] [IsScalarTower K M L]

def baseMap : M ⊗[K] A →ₐ[K] L ⊗[K] A :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom K M L) (AlgHom.id K A)

theorem baseMap_tmul (m : M) (a : A) :
    baseMap M L (m ⊗ₜ[K] a) = algebraMap M L m ⊗ₜ[K] a := by
  rw [baseMap, Algebra.TensorProduct.map_tmul]
  rfl

theorem baseMap_injective : Injective (baseMap (K := K) (A := A) M L) :=
  TensorProduct.map_injective_of_flat_flat (IsScalarTower.toAlgHom K M L).toLinearMap
    (AlgHom.id K A).toLinearMap (algebraMap M L).injective injective_id

theorem baseMap_commutes (f : A →ₐ[K] A) (x : M ⊗[K] A) :
    baseMap M L (extend M f x) = extend L f (baseMap M L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m a => simp only [extend, Algebra.TensorProduct.map_tmul, baseMap_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

attribute [local instance] action

@[instance_reducible] def relative : MulSemiringAction Gal(L / M) (L ⊗[K] A) :=
  MulSemiringAction.compHom _ (AlgEquiv.restrictScalarsHom K)

section Relative
local instance relativeAction : MulSemiringAction Gal(L / M) (L ⊗[K] A) := relative M L

theorem relative_add (s : Gal(L / M)) (x y : L ⊗[K] A) :
    s • (x + y) = s • x + s • y :=
  map_add (Algebra.TensorProduct.map (s.restrictScalars K).toAlgHom (AlgHom.id K A)) x y

theorem relative_mul (s : Gal(L / M)) (x y : L ⊗[K] A) :
    s • (x * y) = s • x * s • y :=
  map_mul (Algebra.TensorProduct.map (s.restrictScalars K).toAlgHom (AlgHom.id K A)) x y

theorem relative_tmul (s : Gal(L / M)) (l : L) (a : A) :
    s • (l ⊗ₜ[K] a) = s l ⊗ₜ[K] a :=
  smul_pure L (s.restrictScalars K) l a

theorem baseMap_fixed (x : M ⊗[K] A) (s : Gal(L / M)) :
    s • baseMap M L x = baseMap M L x := by
  induction x using TensorProduct.inductionOn with
  | tmul m a => rw [baseMap_tmul, relative_tmul, s.commutes]
  | add x y hx hy => rw [map_add, relative_add, hx, hy]

variable [FiniteDimensional M L]

theorem baseMap_finite : (baseMap (K := K) (A := A) M L).Finite := by
  have h : (IsScalarTower.toAlgHom K M L).Finite := RingHom.finite_algebraMap.mpr inferInstance
  exact RingHom.Finite.tensorProductMap h (AlgHom.Finite.of_surjective _ surjective_id)

variable [IsGalois M L]

theorem baseMap_invariants (x : L ⊗[K] A) (hx : ∀ s : Gal(L / M), s • x = x) :
    ∃ y, baseMap M L y = x := by
  have tr (z : L ⊗[K] A) : ∃ y, baseMap M L y = ∑ s : Gal(L / M), s • z := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      exact ⟨a + b, by rw [map_add, ha, hb, ← Finset.sum_add_distrib]; simp only [relative_add]⟩
    | tmul l a =>
      refine ⟨Algebra.trace M L l ⊗ₜ[K] a, ?_⟩
      simp only [baseMap_tmul, relative_tmul, ← sum_tmul, ← trace_eq_sum_automorphisms]
  obtain ⟨t, ht⟩ := Algebra.trace_surjective M L 1
  obtain ⟨a, ha⟩ := tr ((t ⊗ₜ[K] (1 : A)) * x)
  refine ⟨a, ?_⟩
  simp only [relative_mul, relative_tmul, hx] at ha
  rw [← Finset.sum_mul, ← sum_tmul, ← trace_eq_sum_automorphisms, ht, map_one,
    ← Algebra.TensorProduct.one_def, one_mul] at ha
  exact ha

end Relative
end ScottishTwentyFive.Eventual.Scalar
end
