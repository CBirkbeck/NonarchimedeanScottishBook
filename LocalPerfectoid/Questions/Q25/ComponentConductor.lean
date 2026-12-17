module

public import LocalPerfectoid.Questions.Q25.PowerGeneric
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic

/-! # A common denominator for simultaneous lifting from components -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti

variable {A : Type} [CommRing A] [IsReduced A] [IsNoetherianRing A]

/-- Multiplication by a single regular element sends every tuple of
sections on irreducible components into the original ring. -/
theorem conductor :
    ∃ h ∈ nonZeroDivisors A, ∀ z : ∀ j : minimalPrimes A, A ⧸ j.val,
      ∃ y : A, ∀ j, Ideal.Quotient.mk j.val y = Ideal.Quotient.mk j.val h * z j := by
  classical
  let := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  choose s hs hs' using separator (D := A)
  let h := ∑ j, s j
  have hh (j : minimalPrimes A) : Ideal.Quotient.mk j.val h = Ideal.Quotient.mk j.val (s j) := by
    unfold h
    rw [map_sum, Finset.sum_eq_single j]
    · intro i _ hi
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hs' i j (Ne.symm hi))
    · simp
  have hreg (a : A) (ha : h * a = 0) : a = 0 := by
    apply Ideal.injective_pi_quotient_mk_minimalPrimes A
    funext j
    have : j.val.IsPrime := j.property.1.1
    have hn : Ideal.Quotient.mk j.val h ≠ 0 := by
      rw [hh, Ne, Ideal.Quotient.eq_zero_iff_mem]
      exact hs j
    change Ideal.Quotient.mk j.val a = Ideal.Quotient.mk j.val 0
    rw [map_zero]
    apply (mul_eq_zero.mp _).resolve_left hn
    rw [← map_mul, ha, map_zero]
  refine ⟨h, mem_nonZeroDivisors_iff.mpr
    ⟨hreg, fun a ha ↦ hreg a (by rwa [mul_comm])⟩, fun z ↦ ?_⟩
  choose b hb using fun j ↦ Ideal.Quotient.mk_surjective (z j)
  refine ⟨∑ j, s j * b j, fun j ↦ ?_⟩
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_mul, hb, hh]
  · intro i _ hi
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hs' i j (Ne.symm hi)), zero_mul]
  · simp

end ScottishTwentyFive.Eventual.EqualChar
end
