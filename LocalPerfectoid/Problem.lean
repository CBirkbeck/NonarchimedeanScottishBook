module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# Statement of the counterexample

This file depends only on Tau Ceti and Mathlib. It does not import the
construction or any auxiliary predicate from this project. The elements
of T i generate the unit ideal, and d i is the denominator on chart i.
-/

@[expose] public section

namespace LocalPerfectoid

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

/-- A complete Hausdorff uniform Tate domain of characteristic p with
a nonempty adic spectrum, a missing p-th root, and a cover by eight
perfectoid rational localisations. -/
def Statement (p : ℕ) : Prop :=
  ∃ (A : Type) (_r : CommRing A) (_d : IsDomain A) (_ch : CharP A p)
    (_us : UniformSpace A) (_a : IsUniformAddGroup A) (_i : IsTopologicalRing A)
    (_t : IsTateRing A) (_c : CompleteSpace A) (_s : T2Space A),
    IsUniform A ∧
    (∃ z : A, ¬ ∃ y : A, y ^ p = z) ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A) ∧
    (spa (powerBoundedSubring A)).Nonempty ∧
    ∃ (T : Fin 8 → Finset A) (d : Fin 8 → A),
      (∀ i, Ideal.span (T i : Set A) = ⊤) ∧
      (∀ (P : PairOfDefinition A) (i : Fin 8),
        ∃ h : P.HasDenominatorPower (T i) (d i) (Localization.Away (d i)),
          IsPerfectoidTateRing p (ratLoc P (T i) (d i) h)) ∧
      spa (powerBoundedSubring A) =
        ⋃ i, rationalSubset (powerBoundedSubring A) (T i) (d i)

end LocalPerfectoid
