module
public import LocalPerfectoid.Questions.Q20.ClosedTarget

/-! # Reduction to lifting perfectoid targets -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct Solvable SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


/-- Lift a perfectoid target across one principal closed set. Only the
closed target must have the universal extension property. -/
def LiftTarget (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A B G : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [IsReduced B] [Group G] [Fintype G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G],
    Injective (algebraMap A B) → ∀ d : A, (p:A) ∣ d →
    (∀ (S : Type) [CommRing S] [Algebra A S], IsUnit (algebraMap A S d) →
      Algebra.Etale S (S ⊗[A] B)) →
    ClosedTarget d p G B → HasTarget p G A B

variable (p : ℕ) [Fact p.Prime]

theorem step_of_lift (h : LiftTarget p) : Step p := by
  intro A B G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi d hd he I _ _ _ D _ _ _ j hj hc hk hD w hw
  exact (statement_iff_target p G hi w hw).mpr <|
    h A B G hi d hd he (closed_target d G hi j hj hc hk hD)

theorem finite_iff_lift :
    (∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
      [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
      [IsPerfectoidTateRing p R] (w : powerBoundedSubring R)
      (hw : IsPseudoUniformizer (w:R)), FiniteCase p w hw) ↔ LiftTarget p := by
  constructor
  · intro h A B G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi d hd he hc
    obtain ⟨w,hw⟩ := exists_parameter A
    exact (statement_iff_target p G hi w hw).mp (h A w hw B)
  · exact fun h ↦ (finite_iff_step p).mpr (step_of_lift p h)

end ScottishTwenty.Shell
end
