module

public import TauCeti.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.FiniteType

@[expose] public section
namespace ScottishNine
open TauCeti.Localization

noncomputable def chart {A : Type*} [CommRing A] (T : Finset A) (s : A) :
    Subalgebra A (Localization.Away s) :=
  Algebra.adjoin A (Set.range fun t : (T : Set A) => (divBy (t : A) s : Localization.Away s))

def Bound {A : Type*} [CommRing A] (π : A) (T : Finset A) (s : A) : Prop :=
  ∃ n : ℕ, ∀ z : Localization.Away s,
    (∃ d : ℕ, ∀ m : ℕ, (algebraMap A _ π)^d * z^m ∈ chart T s) →
    (algebraMap A _ π)^n * z ∈ chart T s

end ScottishNine
