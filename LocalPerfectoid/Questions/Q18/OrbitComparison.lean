module
public import LocalPerfectoid.Questions.Q18.OrbitMaps
public import LocalPerfectoid.Questions.Q18.OrbitGalois
public import LocalPerfectoid.Questions.Q18.TowerMap
public import LocalPerfectoid.Questions.Q18.AnyPrime

/-! # The monodromy and full frame towers have the same perfectoidness test -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Frames

open TauCeti CategoryTheory AlgebraicGeometry Opposite PreGaloisCategory
open TauCeti.Huber FiniteEtaleScheme Matrix Affinoid
open scoped FintypeCatDiscrete

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

variable {A Ω : Type} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]
    {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (fiber x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

variable [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] (S : Pair A)

open TauCeti.Perfectoid
variable {π : A} (hπ : IsPseudoUniformizer π)

/-- Spectral completion of the connected monodromy tower. -/
abbrev OrbitTotal :=
  Successive.Total (orbitStep x ρ hc) S (orbitStep_surjective x ρ hc S) hπ

theorem orbit_perfectoid_iff :
    IsPerfectoidTateRing p (OrbitTotal x ρ hc S hπ) ↔
      IsPerfectoidTateRing p (Successive.Total (fullStep x ρ hc) S
        (fullStep_surjective x ρ hc S) hπ) :=
  ⟨Successive.perfectoid_of_map (orbitStep x ρ hc) S (orbitStep_surjective x ρ hc S) hπ
      (fullStep x ρ hc) (fullStep_surjective x ρ hc S) (fromOrbit x ρ hc)
      (fromOrbit_step x ρ hc) p,
    Successive.perfectoid_of_map (fullStep x ρ hc) S (fullStep_surjective x ρ hc S) hπ
      (orbitStep x ρ hc) (orbitStep_surjective x ρ hc S) (toOrbit x ρ hc)
      (toOrbit_step x ρ hc) p⟩

theorem orbit_trace_iff :
    IsPerfectoidTateRing p (OrbitTotal x ρ hc S hπ) ↔
      TraceCriterion p (fun i ↦ ↥(Ring x ρ hc i)) (map x ρ hc) := by
  have he : Successive.ringMap (fullStep x ρ hc) = map x ρ hc := by
    funext i j h
    unfold Successive.ringMap map
    rw [fullStep_seq]
  rw [orbit_perfectoid_iff, Successive.criterion, he]

/-- A connected monodromy cover or the whole frame cover gives
the same answer, including in mixed characteristic. -/
theorem orbit_perfectoid_iff_frames :
    IsPerfectoidTateRing p (OrbitTotal x ρ hc S hπ) ↔
      IsPerfectoidTateRing p (Total x ρ hc hπ) := by
  have : IsUniform A := IsStablyUniform.isUniform
  exact (orbit_trace_iff x ρ hc S hπ).trans (perfectoid_iff_any x ρ hc hπ).symm

end ScottishEighteen.Frames
end
