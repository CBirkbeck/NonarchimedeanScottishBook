module

public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# Rational charts of a Tate ring

A finite family of fractions is specified by a common denominator and a
finite set of numerators spanning the unit ideal. We use Tau Ceti's completion
of the algebraic localisation with its rational localisation topology.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse

open TauCeti.Huber TauCeti.Perfectoid

/-- A rational chart whose numerators generate the unit ideal. -/
structure RationalChart (A : Type*) [CommRing A] where
  den : A
  nums : Finset A
  span : Ideal.span (nums : Set A) = ⊤

namespace RationalChart

variable {A : Type*} [CommRing A] (c : RationalChart A)

/-- A valuation belongs to the rational domain. -/
def Contains {Γ : Type*} [LinearOrderedCommMonoidWithZero Γ] (v : Valuation A Γ) : Prop :=
  v c.den ≠ 0 ∧ ∀ x ∈ c.nums, v x ≤ v c.den

variable [TopologicalSpace A] [IsTopologicalRing A]

theorem hden (P : PairOfDefinition A) :
    P.HasDenominatorPower c.nums c.den (Localization.Away c.den) := by
  apply P.hasDenominatorPower_of_isOpen_span
  rw [c.span]
  exact isOpen_univ

/-- The completed rational localisation is perfectoid at p. -/
def Perfectoid [IsTateRing A] (P : PairOfDefinition A) (p : ℕ) [Fact p.Prime] : Prop :=
  let S := Localization.Away c.den
  let h := c.hden P
  letI := P.locUniformSpace c.nums c.den S h
  letI := P.isUniformAddGroup_locUniformSpace c.nums c.den S h
  letI := P.isTopologicalRing_locUniformSpace c.nums c.den S h
  letI := P.isTateRing_completion_locTopology_of_isTateRing c.nums c.den S h
  IsPerfectoidTateRing p (UniformSpace.Completion S)

end RationalChart

end LocalPerfectoid.Sparse

