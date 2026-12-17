module
import Mathlib.Analysis.Normed.Field.Instances
import TauCeti.Analysis.Normed.Field.Completion
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-! # Finitely many norms detecting spectral size over an incomplete field

Embed a finite normal closure into an algebraic closure of the completion
and use conjugates of the induced multiplicative norm. This also handles
inseparability.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic.Boundary
open TauCeti IntermediateField UniformSpace

/-- Pullback of a multiplicative seminorm. -/
def pull {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (v : MulRingSeminorm S) : MulRingSeminorm R where
  toFun x := v (f x)
  map_zero' := by rw [map_zero, map_zero]
  add_le' x y := by rw [map_add]; exact map_add_le_add _ _ _
  neg' x := by rw [map_neg, map_neg_eq_map]
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]

lemma pull_ultra {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {v : MulRingSeminorm S} (hv : IsNonarchimedean v) :
    IsNonarchimedean (pull f v) := by
  intro x y
  change v (f (x + y)) ≤ max (v (f x)) (v (f y))
  rw [map_add]
  exact hv _ _

section Fields
variable (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [Field L] [Algebra K L] [FiniteDimensional K L]

private lemma extends_norm :
    ∃ v : MulRingSeminorm L, IsNonarchimedean v ∧ ∀ a : K, v (algebraMap K L a) = ‖a‖ := by
  let F := Completion K
  have : IsUltrametricDist F := by
    apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    intro x y
    refine Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro a b
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
    exact IsUltrametricDist.norm_add_le_max a b
  let C := AlgebraicClosure F
  let : Algebra K C := ((algebraMap F C).comp (algebraMap K F)).toAlgebra
  let j : L →ₐ[K] C := IsAlgClosed.lift
  let v := spectralMulAlgNorm F C
  let w : MulRingSeminorm C :=
    { toFun := v
      map_zero' := map_zero v
      map_one' := map_one v
      add_le' := map_add_le_add v
      map_mul' := map_mul v
      neg' := map_neg_eq_map v }
  refine ⟨pull j.toRingHom w, pull_ultra _ (show IsNonarchimedean w from
    isNonarchimedean_spectralNorm (K := F) (L := C)), ?_⟩
  intro a
  change v (j (algebraMap K L a)) = _
  rw [j.commutes]
  change spectralNorm F C (algebraMap F C (algebraMap K F a)) = _
  rw [spectralNorm_extends]
  exact Completion.norm_coe a

private lemma spectral_normal [Normal K L] :
    ∃ (v : Gal(L / K) → MulRingSeminorm L), (∀ i, IsNonarchimedean (v i)) ∧
      ∀ x, spectralNorm K L x = ⨆ i, v i x := by
  obtain ⟨v, hv, h₁⟩ := extends_norm K L
  have hv₀ (x : L) (hx : x ≠ 0) : v x ≠ 0 := by
    intro h
    have ht := congrArg v (mul_inv_cancel₀ hx)
    rw [map_mul, h, zero_mul, map_one] at ht
    exact zero_ne_one ht
  let f : AlgebraNorm K L :=
    { toFun := v
      map_zero' := map_zero v
      add_le' := map_add_le_add v
      neg' := map_neg_eq_map v
      mul_le' := fun a b ↦ (map_mul v a b).le
      eq_zero_of_map_eq_zero' := fun x h ↦ by_contra fun hx ↦ hv₀ x hx h
      smul' := fun a b ↦ by rw [Algebra.smul_def, map_mul, h₁] }
  refine ⟨fun σ ↦ pull σ.toAlgHom.toRingHom v, fun _ ↦ pull_ultra _ hv, fun x ↦ ?_⟩
  exact spectralNorm_eq_iSup_of_finiteDimensional_normal K L (f := f)
    (fun x n _ ↦ map_pow v x n) hv h₁ x

/-- A finite extension of an ultrametric field admits a finite family
of multiplicative norms whose maximum is its spectral norm. -/
theorem finite_norms :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (v : ι → MulRingSeminorm L),
      (∀ i, IsNonarchimedean (v i)) ∧ ∀ x, spectralNorm K L x = ⨆ i, v i x := by
  let C := AlgebraicClosure K
  let N := normalClosure K L C
  let j : L →ₐ[K] N := (normalClosure.algHomEquiv K L C).symm IsAlgClosed.lift
  obtain ⟨v, hv, he⟩ := spectral_normal K N
  refine ⟨_, inferInstance, inferInstance, fun i ↦ pull j.toRingHom (v i),
    fun i ↦ pull_ultra _ (hv i), fun x ↦ ?_⟩
  exact (j.spectralNorm_map x).symm.trans (he (j x))

end Fields
end ScottishThirtyNine.Charts.Intrinsic.Boundary
end
