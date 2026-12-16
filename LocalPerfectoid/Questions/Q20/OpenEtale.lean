module
public import LocalPerfectoid.Questions.Q20.NormalLift
public import LocalPerfectoid.Questions.Q20.OpenTopology
public import LocalPerfectoid.Questions.Q20.SwanCriterion

/-! # The finite étale assertion on the open complement -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct Solvable SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


/-- Only the finite étale theorem over perfectoid Tate rings in which
p is a unit is needed on the complement of a trace cut. -/
def EtaleAscent (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S T : Type) [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [IsTateRing S] [CompleteSpace S] [T2Space S] [IsPerfectoidTateRing p S]
    [CommRing T] [Algebra S T] [Module.Finite S T] [Algebra.Etale S T]
    [UniformSpace T] [IsUniformAddGroup T] [IsTopologicalRing T] [IsTateRing T]
    [CompleteSpace T] [T2Space T] [IsModuleTopology S T],
    IsUnit (p:S) → IsPerfectoidTateRing p T

variable (p : ℕ) [hp : Fact p.Prime]

theorem etale_of_finite
    (h : ∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
      [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
      [IsPerfectoidTateRing p R] (w : powerBoundedSubring R)
      (hw : IsPseudoUniformizer (w:R)), FiniteCase p w hw) :
    EtaleAscent p := by
  intro S T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨w,hw⟩ := exists_parameter S
  have hs := (Content.etale_iff_projective_swan (A := S) (B := T) p).mp inferInstance
  exact (Content.etale_iff w hw).mp (sufficient (finite_iff_monic.mp (h S w hw)) hs.2)

theorem EtaleAscent.tensor {A B S : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [IsTateRing S] [CompleteSpace S] [T2Space S] [IsPerfectoidTateRing p S]
    [Algebra A S] [UniformSpace (S ⊗[A] B)] [IsUniformAddGroup (S ⊗[A] B)]
    [IsTopologicalRing (S ⊗[A] B)] [IsTateRing (S ⊗[A] B)]
    [CompleteSpace (S ⊗[A] B)] [T2Space (S ⊗[A] B)] [IsModuleTopology S (S ⊗[A] B)]
    (H : EtaleAscent p) {d : A} (hd : (p:A) ∣ d) (hu : IsUnit (algebraMap A S d))
    (he : Algebra.Etale S (S ⊗[A] B)) : IsPerfectoidTateRing p (S ⊗[A] B) := by
  apply H S (S ⊗[A] B)
  rw [←map_natCast (algebraMap A S)]
  exact isUnit_of_dvd_unit (map_dvd _ hd) hu

end ScottishTwenty.Shell
end
