module
public import LocalPerfectoid.Shared.PerfectPolyFrob
public import TauCeti.RingTheory.Perfectoid.Integral.Completion
public import Mathlib.Data.NNRat.Defs

/-! # The integral perfectoid polynomial algebra with nonnegative rational exponents -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti TauCeti.Perfectoid Function AddMonoidAlgebra
open scoped nonZeroDivisors

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 260000

variable {R : Type} [CommRing R]

abbrev rootPoly (R : Type) [CommRing R] := AddMonoidAlgebra R ℚ≥0

abbrev perfectPoly (π : R) :=
  AdicCompletion (Ideal.span {algebraMap R (rootPoly R) π}) (rootPoly R)

def T (π : R) : perfectPoly π :=
  algebraMap (rootPoly R) (perfectPoly π) (single 1 1)

variable {π : R} {p : ℕ} [hp : Fact p.Prime]

lemma rootPoly_regular (hr : π ∈ R⁰) :
    algebraMap R (rootPoly R) π ∈ (rootPoly R)⁰ := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  ext m
  apply mem_nonZeroDivisors_iff_left.mp hr
  have he := congrArg (fun z : rootPoly R ↦ z.coeff m) hx
  change (single 0 π * x).coeff m = (0 : rootPoly R).coeff m at he
  simpa only [coeff_single_zero_mul,coeff_zero,Finsupp.zero_apply] using he

omit hp in
lemma rootPoly_dvd (hd : π^p ∣ (p:R)) : (algebraMap R (rootPoly R) π)^p ∣ (p:rootPoly R) := by
  simpa only [map_pow,map_natCast] using map_dvd (algebraMap R (rootPoly R)) hd

lemma rational_nsmul (p : ℕ) [hp : Fact p.Prime] : Bijective (fun q : ℚ≥0 ↦ p • q) := by
  have h : (p:ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  simp only [nsmul_eq_mul]
  exact ⟨fun _ _ he ↦ mul_left_cancel₀ h he,fun q ↦ ⟨q/p,mul_div_cancel₀ _ h⟩⟩

theorem rootPoly_frob (hd : π^p ∣ (p:R)) (hf : Bijective (frobeniusModPow p hd)) :
    Bijective (frobeniusModPow p (rootPoly_dvd hd)) := by
  exact ⟨(frobeniusModPow_injective_iff _).mpr
    (LocalPerfectoid.PerfectPoly.poly_inj (rational_nsmul p).1 hd
      ((frobeniusModPow_injective_iff hd).mp hf.1)),
    (frobeniusModPow_surjective_iff _).mpr
      (LocalPerfectoid.PerfectPoly.poly_surj (rational_nsmul p).2 hd
        ((frobeniusModPow_surjective_iff hd).mp hf.2))⟩

lemma perfectPoly_regular (hr : π ∈ R⁰) :
    algebraMap R (perfectPoly π) π ∈ (perfectPoly π)⁰ :=
  isRegular_iff_mem_nonZeroDivisors.mp
    (isRegular_iff_mem_nonZeroDivisors.mpr (rootPoly_regular hr)).adicCompletion

omit hp in
lemma perfectPoly_dvd (hd : π^p ∣ (p:R)) :
    algebraMap R (perfectPoly π) π ^ p ∣ (p:perfectPoly π) := by
  simpa only [map_pow,map_natCast] using map_dvd (algebraMap R (perfectPoly π)) hd

theorem perfectPoly_frob (hd : π^p ∣ (p:R)) (hf : Bijective (frobeniusModPow p hd)) :
    Bijective (frobeniusModPow p (perfectPoly_dvd hd)) :=
by
  generalize_proofs h'
  revert h'
  rw [IsScalarTower.algebraMap_apply R (rootPoly R) (perfectPoly π)]
  intro h'
  exact (frobeniusModPow_adicCompletion_bijective_iff (rootPoly_dvd hd)
    h').mpr (rootPoly_frob hd hf)

theorem perfectPoly_complete (π : R) :
    IsAdicComplete (Ideal.span {algebraMap R (perfectPoly π) π}) (perfectPoly π) := by
  rw [IsScalarTower.algebraMap_apply R (rootPoly R) (perfectPoly π)]
  let w := algebraMap R (rootPoly R) π
  simpa only [Ideal.map_span,Set.image_singleton] using
    AdicCompletion.isAdicComplete_self (Ideal.span {w}) (Submodule.fg_span_singleton w)

theorem perfectPoly_perfectoid (hr : π ∈ R⁰) (hd : π^p ∣ (p:R))
    (hf : Bijective (frobeniusModPow p hd)) :
    IsIntegralPerfectoid p (perfectPoly π) :=
  isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow (rootPoly_regular hr)
    (rootPoly_dvd hd) (rootPoly_frob hd hf)

end ScottishTwenty.Purity
end
