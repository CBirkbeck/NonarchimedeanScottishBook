module

public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.Topology.MetricSpace.SphericallyComplete
public import TauCeti.Topology.MetricSpace.Ultra.Completion
public import TauCeti.Topology.Algebra.Valued.Integer

/-! # Problem 15. Coherence for a possibly incomplete valuation field

The norm takes all positive real values. Spherical completeness
is required only of the metric completion of the fraction field.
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

end ScottishBook.Question15
