module

public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.Topology.MetricSpace.SphericallyComplete
public import TauCeti.Topology.MetricSpace.Ultra.Completion
public import TauCeti.Topology.Algebra.Valued.Integer

/-! # Problem 15. Coherence for a possibly incomplete valuation field

The first target is the positive direction. The second tests all
nonfield perfect valuation domains, including higher rank.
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
