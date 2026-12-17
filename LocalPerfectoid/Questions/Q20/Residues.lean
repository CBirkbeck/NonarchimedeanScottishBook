module
public import LocalPerfectoid.Questions.Q20.Applications
import TauCeti.NumberTheory.Padics.FractionField

/-! # Algebraic residue fields of perfectoid Tate rings in all characteristics -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A]

/-- Frobenius is surjective on the image in any field killing p,
even when the homomorphism has no continuity property. -/
theorem field_image_root {K : Type} [Field K] (f : A →+* K) (h : (p : K) = 0) (a : A) :
    ∃ y : A, f y ^ p = f a := by
  obtain ⟨π, hπ, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
  obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
    (hπ.isTopologicallyNilpotent.pow hp.out.ne_zero)
    ((isOpen_powerBoundedSubring A).mem_nhds (powerBoundedSubring A).zero_mem) a
  rw [← pow_mul, mul_comm p, pow_mul] at hn
  let c := (hπ.isUnit.pow n).unit
  obtain ⟨y, z, hy⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) (R := A)
    ⟨a * c.val ^ p, hn⟩
  have he : a * c.val ^ p - (y : A) ^ p = (p : A) * (z : A) := by
    simpa using congrArg (fun t : powerBoundedSubring A ↦ (t : A)) hy
  replace he := congrArg f he
  rw [map_sub, map_mul, map_pow, map_pow, map_mul, map_natCast, h, zero_mul, sub_eq_zero] at he
  refine ⟨(y : A) * (c⁻¹).val, ?_⟩
  rw [map_mul, mul_pow, ← he, mul_assoc, ← mul_pow, ← map_mul, Units.mul_inv, map_one, one_pow,
    mul_one]

include p in
theorem perfect_residue (q : Ideal A) [q.IsPrime] : PerfectField q.ResidueField := by
  let f := algebraMap A q.ResidueField
  by_cases h : (p : q.ResidueField) = 0
  · have : CharP q.ResidueField p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h
    suffices PerfectRing q.ResidueField p from PerfectRing.toPerfectField _ p
    apply PerfectRing.ofSurjective
    intro x
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A ⧸ q) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨u, hu⟩ := field_image_root p f h a
    obtain ⟨v, hv⟩ := field_image_root p f h b
    refine ⟨f u / f v, ?_⟩
    rw [frobenius_def, div_pow, hu, hv]
    rfl
  · let j := f.comp ((powerBoundedSubring A).subtype.comp (Fourier.constants p _))
    have hj : IsUnit (j (p : ℤ_[p])) := by rw [map_natCast]; exact isUnit_iff_ne_zero.mpr h
    let g : ℚ_[p] →+* q.ResidueField := IsLocalization.Away.lift (p : ℤ_[p]) hj
    have : CharZero q.ResidueField := ⟨fun m n e ↦ Nat.cast_injective (R := ℚ_[p])
      (g.injective (by rw [map_natCast, map_natCast, e]))⟩
    exact PerfectField.ofCharZero

include p in
theorem integral_perfect_residue (A : Type) [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] {B : Type} [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (q : Ideal B) [q.IsPrime] : PerfectField q.ResidueField := by
  let r := q.under A
  have : q.LiesOver r := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver r q
  have := perfect_residue p r
  exact Algebra.IsAlgebraic.perfectField r.ResidueField

end ScottishTwenty.Descent
end
