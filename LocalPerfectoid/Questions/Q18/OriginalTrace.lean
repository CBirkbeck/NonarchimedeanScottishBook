module
public import LocalPerfectoid.Questions.Q18.PlusTrace
public import LocalPerfectoid.Questions.Q18.KernelTotal

/-! # Testing the spectral completion on the original Tate rings -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Analytic
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)] (hi : ∀ i j h, IsEmbedding (σ i j h))
    {π : A 0} (hπ : IsPseudoUniformizer π)

variable [∀ i, IsUniformAddGroup (A i)] [∀ i, CompleteSpace (A i)] [∀ i, T2Space (A i)]

set_option maxHeartbeats 1600000

/-- On complete Hausdorff stages the test uses the original rings.
Their maps to the completion need not be injective. -/
theorem original_trace_iff (p : ℕ) [Fact p.Prime] :
    IsPerfectoidTateRing p (Limit σ hi hπ) ↔ TraceCriterion p A σ := by
  let S i : Pair (A i) := ⟨_,isRingOfIntegralElements_powerBoundedSubring (A i)⟩
  have hc := fun i j h ↦ (hi i j h).continuous
  have hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus :=
    fun i j h ↦ ScottishTwentyOne.Tilde.plus (hc i j h)
  exact perfectoid_iff_original S σ hc hp hπ p

theorem traces_uniformization (p : ℕ) [Fact p.Prime] :
    TraceCriterion p A σ ↔
      TraceCriterion p (fun i ↦ Uniformization (A i)) (uniformMap σ hi) := by
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A 0)
  exact (original_trace_iff σ hi hw p).symm.trans (uniform_trace_iff σ hi hw p)

end ScottishEighteen.Analytic

namespace ScottishEighteen.Frames
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Matrix
open CategoryTheory AlgebraicGeometry Opposite PreGaloisCategory TauCeti.FiniteEtaleScheme
open scoped FintypeCatDiscrete

variable {A Ω : Type} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))] {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (fiber x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

variable [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A]

variable {π : A} (hπ : IsPseudoUniformizer π)

variable [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]

theorem original_trace_iff :
    IsPerfectoidTateRing p (Total x ρ hc hπ) ↔
      TraceCriterion p (fun i ↦ ↥(Ring x ρ hc i)) (map x ρ hc) :=
  Analytic.original_trace_iff _ _ _ p

theorem kernel_trace_iff :
    IsPerfectoidTateRing p (KernelTotal x ρ hc hπ) ↔
      TraceCriterion p (fun i ↦ ↥(Ring x ρ hc i)) (map x ρ hc) :=
  (kernel_iff_frames x ρ hc hπ).trans (original_trace_iff x ρ hc hπ)

end ScottishEighteen.Frames
end
