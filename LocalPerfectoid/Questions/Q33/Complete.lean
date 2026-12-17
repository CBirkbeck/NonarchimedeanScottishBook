module

public import Mathlib.Algebra.CharP.Subring
public import TauCeti.RingTheory.WittVector.Complete
public import TauCeti.RingTheory.Huber.Pair.Complete
public import TauCeti.RingTheory.Perfectoid.PerfectRing

/-!
# The adic completeness input for Problem 33

For an arbitrary ring of integral elements of a characteristic-`p` perfectoid
Tate ring the Witt vectors are `(p,[x])`-adically complete. The element `x`
can be any topologically nilpotent element of the Tate ring.
-/

public section

open TauCeti.Huber TauCeti.Perfectoid

namespace ScottishThirtyThree

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [UniformSpace R]
  [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R]
  [T2Space R] [CharP R p] [IsPerfectoidTateRing p R]

/-- The hypotheses on the coefficient ring used in the weighted construction
hold for every plus ring and every topologically nilpotent element. -/
theorem plus_data (P : Pair R) {x : R} (hx : IsTopologicallyNilpotent x) :
    ∃ a : P.plus, (a : R) = x ∧ PerfectRing P.plus p ∧
      IsAdicComplete (Ideal.span {a}) P.plus := by
  have : PerfectRing R p := IsPerfectoidTateRing.perfectRing
  have := IsPerfectoidTateRing.isUniform p (R := R)
  exact ⟨⟨x, P.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hx⟩, rfl,
    inferInstance,
    P.isRingOfIntegralElements.isAdicComplete_span_singleton_of_isTopologicallyNilpotent hx⟩

/-- Algebraic adic completeness, with no domain or choice of ground field. -/
theorem witt_complete (P : Pair R) {a : P.plus}
    (ha : IsTopologicallyNilpotent (a : R)) :
    IsAdicComplete
      (Ideal.span {(p : WittVector p P.plus), WittVector.teichmuller p a})
      (WittVector p P.plus) := by
  obtain ⟨b, hb, hperf, hcomp⟩ := plus_data p P ha
  obtain rfl : b = a := Subtype.ext hb
  infer_instance

/-- The actual adic topology on `W(R⁺)` is complete and Hausdorff. -/
theorem witt_topology (P : Pair R) {a : P.plus}
    (ha : IsTopologicallyNilpotent (a : R)) :
    letI : WithIdeal (WittVector p P.plus) :=
      ⟨Ideal.span {(p : WittVector p P.plus), WittVector.teichmuller p a}⟩
    CompleteSpace (WittVector p P.plus) ∧ T2Space (WittVector p P.plus) := by
  obtain ⟨b, hb, hperf, hcomp⟩ := plus_data p P ha
  obtain rfl : b = a := Subtype.ext hb
  exact TauCeti.WittVector.completeSpace_and_t2Space_adicTopology_span_p_teichmuller p b

end ScottishThirtyThree
