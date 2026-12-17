module
public import LocalPerfectoid.Questions.Q20.FlatAt
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.AdicCompletion.Basic

/-! # A finite splitting cover condition -/

@[expose] public section
namespace ScottishTwenty.Purity
open TauCeti Function Polynomial
open scoped nonZeroDivisors

def ListCover (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type) [CommRing R] (π : R), π ∈ R⁰ → ∀ (hd : π ^ p ∣ (p : R)),
    Bijective (frobeniusModPow p hd) → ∀ (u : ℕ → R),
    (∀ n, u (n + 1) ^ p = u n) → u 0 = π → ∀ (F : Finset (Polynomial R)),
    (∀ f ∈ F, f.Monic) → ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C),
      FlatAt π C ∧ algebraMap R C π ∈ C⁰ ∧
      IsAdicComplete (Ideal.span {algebraMap R C π}) C ∧
      (∃ hC : algebraMap R C π ^ p ∣ (p : C), Bijective (frobeniusModPow p hC)) ∧
      ∀ f ∈ F, (f.map (algebraMap R C)).Splits

end ScottishTwenty.Purity
