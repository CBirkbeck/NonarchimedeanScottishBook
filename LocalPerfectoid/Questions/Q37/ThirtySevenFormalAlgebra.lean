module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.CharP.Algebra

public section
namespace ScottishThirtySeven
open scoped TensorProduct nonZeroDivisors
open IsLocalRing

/-- In a geometrically reduced algebra in characteristic two, any square
root of a scalar is itself a scalar. Only finite field extensions need
be tested. -/
theorem scalar_of_sq {k : Type} [Field k] [CharP k 2] {C : Type}
    [CommRing C] [Algebra k C]
    (hred : ∀ (L : Type) [Field L] [Algebra k L] [Module.Finite k L], IsReduced (L ⊗[k] C))
    (x : C) (a : k) (hx : x ^ 2 = algebraMap k C a) :
    ∃ b : k, x = algebraMap k C b := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k (AlgebraicClosure k) a)
    (by decide : 0 < 2)
  let L := IntermediateField.adjoin k {y}
  let z : L := ⟨y, IntermediateField.mem_adjoin_simple_self k y⟩
  have hz : z^2 = algebraMap k L a := Subtype.ext hy
  have h : (1 : L) ⊗ₜ[k] x = z ⊗ₜ[k] (1 : C) := by
    cases subsingleton_or_nontrivial (L ⊗[k] C) with
    | inl => exact Subsingleton.elim _ _
    | inr =>
      have hchar : CharP (L ⊗[k] C) 2 :=
        ((algebraMap k (L ⊗[k] C)).charP_iff (algebraMap k _).injective 2).mp inferInstance
      let hred' : IsReduced (L ⊗[k] C) := hred L
      apply sub_eq_zero.mp
      apply hred'.eq_zero
      refine ⟨2, ?_⟩
      rw [sub_pow_char (p:=2) (R:=L ⊗[k] C), Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
        one_pow, one_pow, hz, hx, ← Algebra.TensorProduct.algebraMap_apply',
        Algebra.TensorProduct.algebraMap_apply, sub_self]
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : L) ≠ 0)
  have h' := congrArg (TensorProduct.lid k C) (congrArg (f.rTensor C) h)
  rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    TensorProduct.lid_tmul, hf, one_smul, Algebra.smul_def, mul_one] at h'
  exact ⟨f z, h'⟩

/-- Clear the denominator of a scalar in the generic fibre, even without
a torsion-freeness hypothesis on the algebra. -/
theorem fraction_of_scalar_fibre {R K B : Type} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing B] [Algebra R B]
    (x : B) (a : K) (h : (1 : K) ⊗ₜ[R] x = algebraMap K (K ⊗[R] B) a) :
    ∃ q b : R, q ≠ 0 ∧ algebraMap R B q * x = algebraMap R B b := by
  obtain ⟨⟨b,q⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors R) a
  change a * algebraMap R K q = algebraMap R K b at hq
  have he : (TensorProduct.mk R K B 1) (algebraMap R B q * x) =
      (TensorProduct.mk R K B 1) (algebraMap R B b) := by
    change (1 : K) ⊗ₜ[R] (algebraMap R B q * x) = (1 : K) ⊗ₜ[R] algebraMap R B b
    have hmul : (1 : K) ⊗ₜ[R] (algebraMap R B q * x) =
        ((1 : K) ⊗ₜ[R] algebraMap R B q) * ((1 : K) ⊗ₜ[R] x) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hmul, h,
      ← Algebra.TensorProduct.algebraMap_apply', ← Algebra.TensorProduct.algebraMap_apply',
      IsScalarTower.algebraMap_apply R K _ (q:R), IsScalarTower.algebraMap_apply R K _ b,
      mul_comm, ← map_mul, hq]
  obtain ⟨r, hr⟩ := (IsLocalizedModule.eq_iff_exists R⁰ (TensorProduct.mk R K B 1)).mp he
  refine ⟨r.val * q.val, r.val * b,
    mul_ne_zero (nonZeroDivisors.ne_zero r.property) (nonZeroDivisors.ne_zero q.property), ?_⟩
  change r.val • (algebraMap R B q.val * x) = r.val • algebraMap R B b at hr
  rw [Algebra.smul_def, Algebra.smul_def] at hr
  rw [map_mul, map_mul, mul_assoc]
  exact hr

/-- Geometric reducedness of the generic fibre prevents a characteristic-two
algebra from introducing new square roots of scalars, up to clearing a
nonzero denominator. -/
theorem fraction_of_sq_generic {R B : Type} [CommRing R] [IsDomain R] [CharP R 2]
    [CommRing B] [Algebra R B]
    (hred : let k := (⊥ : Ideal R).ResidueField
      ∀ (L : Type) [Field L] [Algebra k L] [Module.Finite k L],
        IsReduced (L ⊗[k] ((⊥ : Ideal R).Fiber B)))
    (x : B) (a : R) (h : x ^ 2 = algebraMap R B a) :
    ∃ q b : R, q ≠ 0 ∧ algebraMap R B q * x = algebraMap R B b := by
  let k := (⊥ : Ideal R).ResidueField
  have hchar : CharP k 2 :=
    ((algebraMap R k).charP_iff (IsFractionRing.injective R k) 2).mp inferInstance
  have he : ((1 : k) ⊗ₜ[R] x) ^ 2 = algebraMap k (k ⊗[R] B) (algebraMap R k a) := by
    rw [Algebra.TensorProduct.tmul_pow, h, one_pow,
      ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  obtain ⟨c, hc⟩ := scalar_of_sq hred _ _ he
  exact fraction_of_scalar_fibre x c hc

/-- A fraction over a localization at a prime is a fraction over the
original domain. -/
theorem fraction_atPrime {R : Type} [CommRing R] [IsDomain R] (m : Ideal R) [m.IsPrime]
    {B : Type} [CommRing B] [Algebra (Localization.AtPrime m) B] (x : B)
    (h : ∃ q b : Localization.AtPrime m, q ≠ 0 ∧
      algebraMap (Localization.AtPrime m) B q * x = algebraMap (Localization.AtPrime m) B b) :
    let φ := (algebraMap (Localization.AtPrime m) B).comp (algebraMap R (Localization.AtPrime m))
    ∃ q b : R, q ≠ 0 ∧ φ q * x = φ b := by
  let L := Localization.AtPrime m
  let ι := algebraMap R L
  let j := algebraMap L B
  obtain ⟨q, b, hq, he⟩ := h
  obtain ⟨⟨r,s⟩, hs⟩ := IsLocalization.surj m.primeCompl q
  obtain ⟨⟨u,v⟩, hv⟩ := IsLocalization.surj m.primeCompl b
  change q * ι s = ι r at hs
  change b * ι v = ι u at hv
  change j q * x = j b at he
  have hr : r ≠ 0 := by
    intro h
    rw [h, map_zero] at hs
    exact hq ((IsLocalization.map_units L s).mul_left_eq_zero.mp hs)
  refine ⟨r * v.val, u * s.val, mul_ne_zero hr
    (nonZeroDivisors.ne_zero (m.primeCompl_le_nonZeroDivisors v.property)), ?_⟩
  change j (ι (r * v.val)) * x = j (ι (u * s.val))
  rw [map_mul ι, map_mul ι, ← hs, ← hv, map_mul j, map_mul j, map_mul j, map_mul j, ← he]
  ac_rfl

end ScottishThirtySeven
