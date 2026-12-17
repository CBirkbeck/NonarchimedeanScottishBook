module

public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Huber.NoetherianType.Tate

/-!
# A uniform Tate domain preserving divisibility of constants

Over a noetherian domain `R`, invert the parameter of `R⟦X⟧` and take the
images of the ideals `(X^n)` as a basis of neighbourhoods of zero.
-/

@[expose] public section

open PowerSeries TauCeti.Huber
open scoped nonZeroDivisors

namespace ScottishThirtySeven.Ramified

/-- Clear a denominator `X^n` and compare the coefficients in degree `n`. -/
theorem constant_dvd {R A : Type*} [CommRing R] [IsDomain R] [CommRing A]
    [Algebra (PowerSeries R) A] [IsLocalization.Away (X : PowerSeries R) A]
    (a b : R) (h : algebraMap (PowerSeries R) A (C a) ∣ algebraMap (PowerSeries R) A (C b)) :
    a ∣ b := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨n, g, hg⟩ := IsLocalization.Away.surj (X : PowerSeries R) z
  have hX : (X : PowerSeries R) ∈ (PowerSeries R)⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr X_ne_zero
  have he : C b * X ^ n = C a * g := by
    apply IsLocalization.injective A (Submonoid.powers_le.mpr hX)
    rw [map_mul, map_mul, map_pow, hz, mul_assoc, hg]
  refine ⟨coeff n g, ?_⟩
  simpa [coeff_C_mul, coeff_X_pow] using congrArg (coeff n) he

/-- The Laurent series Tate domain is complete and uniform with a noetherian
ring of definition. The map of constants reflects divisibility. -/
theorem base (R : Type) [CommRing R] [IsNoetherianRing R] [IsDomain R] :
    ∃ (A : Type) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
      (_ : IsTopologicalRing A) (_ : IsTateRing A) (_ : CompleteSpace A) (_ : T2Space A)
      (_ : IsDomain A) (_ : IsUniform A) (_ : IsStronglyNoetherian A)
      (P : PairOfDefinition A) (j : R →+* A),
      IsNoetherianRing P.ringOfDefinition ∧ (∀ r, j r ∈ P.ringOfDefinition) ∧
      ∀ a b, j a ∣ j b → a ∣ b := by
  let A := Localization.Away (X : PowerSeries R)
  have hX : (X : PowerSeries R) ∈ (PowerSeries R)⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr X_ne_zero
  have : IsDomain A :=
    IsLocalization.isDomain_of_le_nonZeroDivisors A (Submonoid.powers_le.mpr hX)
  let : UniformSpace A := awayUniformSpace (X : PowerSeries R) A
  have : IsUniformAddGroup A := isUniformAddGroup_awayUniformSpace (π := (X : PowerSeries R))
  have : IsTopologicalRing A := isTopologicalRing_awayTopology (π := (X : PowerSeries R))
  have h := hasBasis_nhds_zero_awayTopology (π := (X : PowerSeries R)) (A := A)
  have : IsTateRing A := isTateRing_of_hasBasis h
  have : CompleteSpace A := completeSpace_of_hasBasis h hX
  have : T2Space A := t2Space_of_hasBasis h hX
  have : IsUniform A := isUniform_of_dvd_of_pow_dvd_pow h (p := 2) (by decide) hX
    fun _ hd ↦ prime_X.dvd_of_dvd_pow ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
  let ι := algebraMap (PowerSeries R) A
  let P := PairOfDefinition.ofIsPseudoUniformizer ι.range
    (isOpen_range_algebraMap_of_hasBasis h) (isBounded_range_algebraMap_of_hasBasis h)
    (isPseudoUniformizer_algebraMap_of_hasBasis h) ⟨X, rfl⟩
  have heq : P.ringOfDefinition = ι.range := by
    exact PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition _ _ _ _ _
  have hP : IsNoetherianRing P.ringOfDefinition := by
    rw [heq]
    exact isNoetherianRing_of_surjective _ _ ι.rangeRestrict ι.rangeRestrict_surjective
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, P.isStronglyNoetherian,
    P, ι.comp C, hP, ?_, constant_dvd (A := A)⟩
  rw [heq]
  exact fun r ↦ ⟨C r, rfl⟩

end ScottishThirtySeven.Ramified
