module

public import LocalPerfectoid.Questions.Q32.Taylor32Strict
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Iterate

/-!
# Lifting contractive deformations of the active coefficient algebra

Variables moved out of the coefficient algebra are still present on the
chart. This property keeps track of lifts for the remaining variables.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Ind32
open TauCeti.Huber Taylor32 Filter Topology

abbrev Disc (K σ : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ => 1)

variable (K : Type) [NontriviallyNormedField K] {T : Type} [NormedCommRing T] [Algebra K T]
  {U : Type} [CommRing U] [TopologicalSpace U] [IsTopologicalRing U] [IsTateRing U]

def Lift (b : T →+* U) : Prop :=
  Continuous b ∧ ∀ (φ : K → T →ₐ[K] T),
    (∀ d x, ‖φ d x‖ ≤ ‖x‖) → (∀ d x, ‖x - φ d x‖ ≤ ‖d‖ * ‖x‖) →
    ∃ (π : K) (ψ : K → U →+* U), Tame (𝓝 (0 : K)) ψ (b (algebraMap K T π)) ∧
      ∀ᶠ d in 𝓝 (0 : K), ∀ z : T, ψ d (b z) = b (φ d z)

end LocalPerfectoid.ScottishBook.Ind32
