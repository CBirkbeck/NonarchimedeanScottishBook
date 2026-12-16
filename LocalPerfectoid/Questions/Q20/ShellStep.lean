module
public import LocalPerfectoid.Questions.Q20.RankZero
public import LocalPerfectoid.Questions.Q20.OrbitTest
public import LocalPerfectoid.Questions.Q20.TraceRank
public import LocalPerfectoid.Questions.Q20.TraceAction
public import Mathlib.RingTheory.Etale.Basic

/-! # The open and closed pieces of the finite group test -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


/-- Perfectoid uniform completion of the Swan object for every parameter. -/
def Good (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] (B : Type) [CommRing B] [Algebra A B] [Module.Finite A B] : Prop :=
  ∀ (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)), Statement p w hw B

/-- The étale condition only concerns the open complement. -/
def Step (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A B G : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [IsReduced B] [Group G] [Fintype G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G],
    Injective (algebraMap A B) → ∀ d : A, (p:A) ∣ d →
    (∀ (S : Type) [CommRing S] [Algebra A S], IsUnit (algebraMap A S d) →
      Algebra.Etale S (S ⊗[A] B)) →
    let I := (Ideal.span {d}).radical.closure
    let _ : IsClosed (I : Set A) := isClosed_closure
    let _ : UniformSpace (A ⧸ I) := IsTopologicalAddGroup.rightUniformSpace _
    let _ : IsUniformAddGroup (A ⧸ I) := isUniformAddGroup_of_addCommGroup
    ∀ (D : Type) [CommRing D] [Algebra (A ⧸ I) D] [Module.Finite (A ⧸ I) D] (j : B →+* D),
      Surjective j → (∀ a : A, j (algebraMap A B a) = algebraMap (A ⧸ I) D (Ideal.Quotient.mk I a)) →
      RingHom.ker j = (I.map (algebraMap A B)).radical → Good p (A ⧸ I) D → Good p A B

variable {A B ι : Type} [CommRing A] [CommRing B] [Algebra A B]
    (p : ℕ) (G : Type) [Fintype G] (t : B →ₗ[A] A) (b : ι → B)

def cut {r : ℕ} (z : (Fin r → ι) × (Fin r → ι)) : A :=
  (p:A) * Fintype.card G * minor t b z.1 z.2

theorem cut_map {C D : Type} [CommRing C] [CommRing D] [Algebra C D]
    (s : D →ₗ[C] C) (f : A →+* C) (g : B →+* D)
    (he : ∀ x, s (g x) = f (t x)) {r : ℕ} (z : (Fin r → ι) × (Fin r → ι)) :
    cut p G s (g ∘ b) z = f (cut p G t b z) := by
  unfold cut
  rw [map_mul,map_mul,map_natCast,map_natCast,minor_map t b s f g he]

end ScottishTwenty.Shell
end
