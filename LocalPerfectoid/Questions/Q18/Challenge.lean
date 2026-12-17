module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# Problem 18: an explicit finite-level trace test

The levels `A i` are complete Tate normed rings with power-multiplicative norms.
Their compatible isometric embeddings have dense union in the complete Tate
ring `B`. A map from a field to `B` covers both characteristic `p` and the case
where `p` is invertible. The target says that `B` is perfectoid exactly when the
following test, stated entirely at finite levels, holds.

Choose a pseudo-uniformizer `π` at one level with `p = π^(2p+2) u` for a
power-bounded `u`. For every power-bounded `a` at any later level, a still later
level must supply an element integral over its power-bounded subring in
`A j[Z]/(Z^p - π^(2p) Z - a)`, whose algebraic trace is `π`.
The polynomial, quotient algebra, trace condition and tower criterion are all
defined in this file. `IsPseudoUniformizer` means an invertible topologically
nilpotent element, and `powerBoundedSubring` is the usual ring of elements with
bounded powers.

This is a criterion for spectral tower completions. Constructing the tower from
a local system, or a general geometric monodromy classification, is outside
this formal statement.

## The problem as posed

Problem 18 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, from a suggestion of Ruochuan Liu, 22 January 2016 (wording lightly
edited):

Let `(A, A⁺)` be an adic affinoid algebra over `ℚ_p`, and let `(B, B⁺)` be the
total space of a `ℤ_p`-local system `L` over `Spa(A, A⁺)`. Under what conditions
is `B` perfectoid?

## What was known before

If `A` is a `p`-adic field, `B` is perfectoid exactly when `L` does not become
trivial over the maximal unramified extension, by Sen's theorem. Kedlaya notes
that the general case needs a more complicated criterion. Recent work relates
perfectoidness to geometric Sen operators: He (arXiv:2407.14488) shows that
nonvanishing of these operators forces perfectoidness of stalks, and Qiu–Yu
(arXiv:2609.08287) show that a perfectoid torsor need not have surjective Sen
map.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter Polynomial

namespace ScottishBook.Question18

/-- The degree-`p` polynomial used in the trace test. -/
def testPoly {R : Type*} [CommRing R] (p : ℕ) (π a : R) : R[X] :=
  X^p - (Polynomial.C (π^(2*p)) * X + Polynomial.C a)

/-- The test algebra is the polynomial quotient obtained by adjoining a root. -/
abbrev testRing {R : Type*} [CommRing R] (p : ℕ) (π a : R) :=
  AdjoinRoot (testPoly p π a)

/-- An integral element in the explicit test algebra has trace exactly `π`. -/
def HasTrace {R : Type} [CommRing R] (p : ℕ) (Rplus : Subring R) (π a : R) : Prop :=
  ∃ x : testRing p π a, IsIntegral Rplus x ∧ Algebra.trace R _ x = π

/-- A trace test involving only the rings at finite levels and their transition maps. -/
def TraceCriterion (p : ℕ) (A : ℕ → Type) [∀ i, CommRing (A i)]
    [∀ i, UniformSpace (A i)] [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j) : Prop :=
  ∃ n, ∃ π : A n, IsPseudoUniformizer π ∧
    (∃ u ∈ powerBoundedSubring (A n), (p : A n) = π^(2*p+2)*u) ∧
    ∀ i, ∀ hi : n ≤ i, ∀ a ∈ powerBoundedSubring (A i),
      ∃ j, ∃ hj : i ≤ j,
        HasTrace p (powerBoundedSubring (A j)) (σ n j (hi.trans hj) π) (σ i j hj a)

/-- Perfectoidness of the completion is equivalent to the explicit trace criterion. -/
def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : ℕ → Type)
      [∀ i, NormedCommRing (A i)] [∀ i, IsTateRing (A i)] [∀ i, CompleteSpace (A i)]
      (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
      (_hA : ∀ i, IsPowMul (‖·‖ : A i → ℝ))
      {B : Type} [NormedCommRing B] [IsTateRing B] [CompleteSpace B]
      {K : Type} [Field K] (_f : K →+* B) (ι : ∀ i, A i →+* B)
      (_hι : ∀ i, Isometry (ι i)) (_hσ : ∀ i j h x, ι j (σ i j h x) = ι i x)
      (_hd : Dense (⋃ i, Set.range (ι i))),
    IsPerfectoidTateRing p B ↔ TraceCriterion p A σ

end ScottishBook.Question18
end
