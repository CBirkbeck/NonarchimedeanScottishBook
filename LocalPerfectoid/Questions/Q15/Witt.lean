module
public import LocalPerfectoid.Questions.Q15.Coherent
public import Mathlib.RingTheory.WittVector.Complete

/-! # Coherence of the full ring of p-typical Witt vectors -/

@[expose] public section
namespace ScottishFifteen
open TauCeti WittVector

variable (p : ℕ) [Fact p.Prime] {V : Type} [CommRing V] [CharP V p] [PerfectRing V p]

/-- The value topology of V need not be complete. The chain hypothesis
only tests affine cosets modulo one fixed nonzero scalar. -/
theorem witt [IsCoherentRing V] (h : BoundedChains V) :
    IsCoherentRing (WittVector p V) := by
  have hp : (p : WittVector p V) ∈ nonZeroDivisors (WittVector p V) :=
    mem_nonZeroDivisors_iff_right.mpr eq_zero_of_p_mul_eq_zero
  apply coherent _ hp constantCoeff (constantCoeff_surjective p) _ h
  intro x
  rw [← RingHom.mem_ker, ker_constantCoeff, Ideal.mem_span_singleton]

end ScottishFifteen
