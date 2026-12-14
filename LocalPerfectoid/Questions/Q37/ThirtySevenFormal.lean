module

public import LocalPerfectoid.Questions.Q37.ThirtySevenFormalAlgebra
public import LocalPerfectoid.Questions.Q37.ThirtySevenFormalSeries

public import TauCeti.RingTheory.RegularLocalRing.GRing
import Mathlib.RingTheory.PowerSeries.Inverse

public section
namespace ScottishThirtySeven
open TauCeti.Excellence TauCeti.Huber Filter Topology IsLocalRing PowerSeries
open scoped TensorProduct

/-- A characteristic-two G-domain cannot acquire a new square root of
a scalar in a completed local ring, outside the fraction field. -/
theorem fraction_of_sq_gring {R : Type} [CommRing R] [IsDomain R] [CharP R 2]
    [IsGRing R] (m : Ideal R) [m.IsPrime] :
    let D := Localization.AtPrime m
    let S := AdicCompletion (maximalIdeal D) D
    let φ := (algebraMap D S).comp (algebraMap R D)
    ∀ (x : S) (a : R), x ^ 2 = φ a →
      ∃ q b : R, q ≠ 0 ∧ φ q * x = φ b := by
  let D := Localization.AtPrime m
  let S := AdicCompletion (maximalIdeal D) D
  let k := (⊥ : Ideal D).ResidueField
  have hchar : CharP D 2 := ((algebraMap R D).charP_iff
    (IsLocalization.injective D m.primeCompl_le_nonZeroDivisors) 2).mp inferInstance
  have hgeo : GeometricallyRegular k ((⊥ : Ideal D).Fiber S) := inferInstance
  have hred (L : Type) [Field L] [Algebra k L] [Module.Finite k L] :
      IsReduced (L ⊗[k] ((⊥ : Ideal D).Fiber S)) := by
    have hreg : IsRegularRing (L ⊗[k] ((⊥ : Ideal D).Fiber S)) :=
      GeometricallyRegular.isRegularRing_tensorProduct_of_finite L
    exact @TauCeti.IsRegularRing.isReduced _ _ hreg
  intro _ _ _ x a hx
  exact fraction_atPrime m x (fraction_of_sq_generic hred x (algebraMap R D a) hx)

/-- A formal square root of a restricted series that cannot be written
as a quotient of restricted series obstructs the G-ring property of
the one-variable Tate algebra. -/
theorem not_gring_series (A : Type) [Field A] [CharP A 2] [UniformSpace A]
    [IsUniformAddGroup A] [NonarchimedeanRing A] [T2Space A] [CompleteSpace A]
    (g : PowerSeries A) (hg : Tendsto (fun i => coeff i (g ^ 2)) atTop (𝓝 0))
    (hnot : ∀ q b : PowerSeries A, q ≠ 0 →
      Tendsto (fun i => coeff i q) atTop (𝓝 0) →
      Tendsto (fun i => coeff i b) atTop (𝓝 0) → q * g ≠ b) :
    ¬IsGRing (restrictedMvPowerSeriesCompletion 1 A) := by
  intro h
  obtain ⟨B, ⟨e⟩, hB⟩ := exists_restricted_subring A
  have hGB : IsGRing B := IsGRing.of_ringEquiv e
  have hchar : CharP B 2 := (B.subtype.charP_iff Subtype.val_injective 2).mpr inferInstance
  obtain ⟨m, hm, F, hinj, hF⟩ := exists_formal_completion B hB
  let a : B := ⟨g ^ 2, (hB _).mpr hg⟩
  obtain ⟨q, b, hq, he⟩ := fraction_of_sq_gring m (F g) a
    (by rw [← map_pow]; exact hF a)
  apply hnot q b (fun hq' => hq (Subtype.ext hq')) ((hB _).mp q.property) ((hB _).mp b.property)
  apply hinj
  rw [map_mul, hF, hF]
  exact he

end ScottishThirtySeven
