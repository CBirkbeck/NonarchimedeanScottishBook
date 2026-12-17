module

public import LocalPerfectoid.Questions.Q20.Coefficient
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances

import TauCeti.NumberTheory.Padics.FractionField

/-! # Perfect residue fields of integral perfectoid rings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content

open TauCeti TauCeti.Perfectoid

variable (p : ℕ) [hp : Fact p.Prime] {S : Type} [CommRing S] [IsIntegralPerfectoid p S]

include p in
/-- Every algebraic residue field of the integral perfectoid base is
perfect. In residue characteristic p, Frobenius descends to the image of
the base and then to its fraction field. Otherwise the field contains
the p-adic numbers. -/
theorem perfect_residue (q : Ideal S) [q.IsPrime] : PerfectField q.ResidueField := by
  let f := algebraMap S q.ResidueField
  by_cases h : (p : q.ResidueField) = 0
  · have : CharP q.ResidueField p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h
    have root (a : S) : ∃ u : S, f u ^ p = f a := by
      obtain ⟨u, v, he⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := p) a
      have he' := congrArg f he
      rw [map_sub, map_mul, map_pow, map_natCast, h, zero_mul, sub_eq_zero] at he'
      exact ⟨u, he'.symm⟩
    suffices PerfectRing q.ResidueField p from PerfectRing.toPerfectField _ p
    apply PerfectRing.ofSurjective
    intro x
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (S ⧸ q) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨u, hu⟩ := root a
    obtain ⟨v, hv⟩ := root b
    refine ⟨f u / f v, ?_⟩
    rw [frobenius_def, div_pow, hu, hv]
    rfl
  · let j := f.comp (Fourier.constants p S)
    have hj : IsUnit (j (p : ℤ_[p])) := by rw [map_natCast]; exact isUnit_iff_ne_zero.mpr h
    let g : ℚ_[p] →+* q.ResidueField := IsLocalization.Away.lift (p : ℤ_[p]) hj
    have : CharZero q.ResidueField := ⟨fun m n e ↦ Nat.cast_injective (R := ℚ_[p])
      (g.injective (by rw [map_natCast, map_natCast, e]))⟩
    exact PerfectField.ofCharZero

end ScottishTwenty.Content
end
