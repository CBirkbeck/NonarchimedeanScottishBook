module

public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.Topology.MetricSpace.SphericallyComplete
public import TauCeti.Topology.MetricSpace.Ultra.Completion
public import TauCeti.Topology.Algebra.Valued.Integer

/-!
# Problem 15: coherence of the Witt vectors of a perfect valuation ring

`Classification` answers the problem. For a perfect valuation domain `V` of characteristic `p`
which is not a field, `W(V)` is coherent exactly when `V` is the valuation ring of a real-valued
norm on its fraction field `K` which takes every positive real value, and the completion of `K`
is spherically complete. Valuations of higher rank are included, and `K` need not be complete.

`Statement` is the positive direction. `Examples` gives, for every prime, a countable `V` for
which `W(V)` is not coherent and an incomplete `K` for which it is.

## The problem as posed

Problem 15 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 29 December 2015 (wording lightly edited):

Let `R` be a perfect valuation ring of characteristic `p` which is not a field. Is the ring
`W(R)` coherent?

## What was known before

The answer is negative when the value group of `R` is not the real numbers, by Kedlaya
(<https://arxiv.org/abs/1602.09016>), Theorem 1.2. Kedlaya expected a negative answer in all
cases. Wang (<https://arxiv.org/abs/2608.04897>), Theorem 1.1, settled the remaining case when the
fraction field is complete: the ring is coherent exactly when this field is spherically complete.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
namespace ScottishBook.Question15
open TauCeti UniformSpace

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type) [CommRing V] [IsDomain V] [CharP V p]
    [PerfectRing V p] (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [Algebra V K] [IsFractionRing V K] [SphericallyCompleteSpace (Completion K)],
    (∀ x : K, ‖x‖ ≤ 1 ↔ ∃ v : V, algebraMap V K v = x) →
    (∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) → IsCoherentRing (WittVector p V)

def Classification : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type) [CommRing V] [IsDomain V]
    [ValuationRing V] [CharP V p] [PerfectRing V p], ¬IsField V →
    (IsCoherentRing (WittVector p V) ↔
      ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
        (_ : Algebra V K) (_ : IsFractionRing V K),
        (∀ x : K, ‖x‖ ≤ 1 ↔ ∃ v : V, algebraMap V K v = x) ∧
        (∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) ∧ SphericallyCompleteSpace (Completion K))

open scoped NormedField Valued in
def Examples : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V)
        (_ : CharP V p) (_ : PerfectRing V p) (_ : Countable V),
      ¬IsField V ∧ ¬IsCoherentRing (WittVector p V)) ∧
    (∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
          (_ : CharP K p) (_ : PerfectRing K p) (_ : CharP (Valued.integer K) p)
          (_ : PerfectRing (Valued.integer K) p),
        ¬CompleteSpace K ∧ SphericallyCompleteSpace (Completion K) ∧
        (∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) ∧ ¬IsField (Valued.integer K) ∧
        IsCoherentRing (WittVector p (Valued.integer K)))

end ScottishBook.Question15
