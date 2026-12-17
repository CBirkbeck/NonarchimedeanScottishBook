module
public import LocalPerfectoid.Questions.Q20.FlatAt
public import TauCeti.RingTheory.Perfectoid.Integral.Completion
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-! # The assertion for one monic equation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open Function Polynomial TauCeti TauCeti.Perfectoid
open scoped nonZeroDivisors

def OneRoot (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type) [CommRing R] (π : R), π ∈ R⁰ → ∀ hd : π ^ p ∣ (p : R),
    Bijective (frobeniusModPow p hd) →
    ∀ u : ℕ → R, (∀ n, u (n + 1) ^ p = u n) → u 0 = π →
    ∀ F : R[X], F.Monic → 0 < F.natDegree →
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C), FlatAt π C ∧
        algebraMap R C π ∈ C⁰ ∧ IsAdicComplete (Ideal.span {algebraMap R C π}) C ∧
        (∃ h : (algebraMap R C π) ^ p ∣ (p : C), Bijective (frobeniusModPow p h)) ∧
        ∃ x : C, aeval x F = 0

end ScottishTwenty.Purity
end
