module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# Question 2: a uniform ring with a perfectoid rational cover

For every prime `p`, construct a complete Hausdorff uniform Tate domain `A`
of characteristic `p` such that:

* its adic spectrum `Spa(A, A°)` is nonempty;
* Frobenius on `A` is not surjective, and `A` is not perfectoid at any prime;
* eight rational subsets cover its spectrum, and every corresponding completed
  rational localization is perfectoid at `p`.

The statement below gives all the data and hypotheses explicitly. Here
`powerBoundedSubring A` is `A°`, `spa` is the adic spectrum, `rationalSubset`
is the subset cut out by the numerator family `T i` and denominator `d i`,
and `ratLoc` is its completed rational localization. These are the imported
Tau Ceti definitions, not predicates defined in the solution.

The unit-ideal condition makes each numerator family admissible. Localization
perfectoidness is required for every pair of definition of `A`. The presentation
constructed by the solution is nonsheafy; this is the uniform rational-cover
form of Question 2, not the additional sheafy or stably uniform variant.
-/

@[expose] public section

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

namespace ScottishBook.Question02

/-- The full equal-characteristic counterexample, with no hidden project predicate. -/
def Statement : Prop :=
  ∀ p : ℕ, p.Prime →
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

end ScottishBook.Question02
