module
public import LocalPerfectoid.Questions.Q20.ShellStep

/-! # A finite descending induction on the minors of the group trace -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


variable (p : ℕ) [hp : Fact p.Prime] (G : Type) [Group G] [Fintype G] (ι : Type)

abbrev Labels (ι : Type) (r : ℕ) := (Fin r → ι) × (Fin r → ι)

/-- All the weighted minors of size r vanish. -/
def RankCase (r : ℕ) : Prop :=
  ∀ (A B : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [IsReduced B]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G],
    Injective (algebraMap A B) → ∀ t : B →ₗ[A] A,
    (∀ x, algebraMap A B (t x) = ∑ g : G, g • x) →
    ∀ b : ι → B, Submodule.span A (Set.range b) = ⊤ →
    (∀ z : Labels ι r, cut p G t b z = 0) → Good p A B

/-- Among the weighted minors of size r, only those indexed by s can
remain nonzero. The size r+1 minors have already been killed. -/
def ListCase (r : ℕ) (s : Finset (Labels ι r)) : Prop :=
  ∀ (A B : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [IsReduced B]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G],
    Injective (algebraMap A B) → ∀ t : B →ₗ[A] A,
    (∀ x, algebraMap A B (t x) = ∑ g : G, g • x) →
    ∀ b : ι → B, Submodule.span A (Set.range b) = ⊤ →
    (∀ z : Labels ι (r+1), cut p G t b z = 0) →
    (∀ z : Labels ι r, z ∉ s → cut p G t b z = 0) → Good p A B

theorem rank_zero : RankCase p G ι 0 := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi t ht b hb h
  let z : Labels ι 0 := (Fin.elim0,Fin.elim0)
  have h' : (p:A) * Fintype.card G = 0 := by
    simpa only [cut,minor,Matrix.det_isEmpty,mul_one] using h z
  exact in_char_p p (prime_zero p Fintype.card_pos h') B

variable [Fintype ι]

open scoped Classical in
theorem next_rank {r : ℕ} (ih : RankCase p G ι r)
    (single : ∀ (s : Finset (Labels ι r)) (z : Labels ι r), ListCase p G ι r s →
      ListCase p G ι r (insert z s)) : RankCase p G ι (r+1) := by
  classical
  have aux (s : Finset (Labels ι r)) : ListCase p G ι r s := by
    induction s using Finset.induction_on with
    | empty =>
      intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi t ht b hb _ h
      exact ih A B hi t ht b hb (fun z ↦ h z (Finset.notMem_empty _))
    | @insert z s _ hs => exact single s z hs
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi t ht b hb h
  exact aux Finset.univ A B hi t ht b hb h
    (fun z hz ↦ (hz (Finset.mem_univ _)).elim)

theorem of_rank_cases (H : RankCase p G ι (Fintype.card ι + 1)) :
  ∀ (A B : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [IsReduced B]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G],
    Injective (algebraMap A B) → ∀ t : B →ₗ[A] A,
    (∀ x, algebraMap A B (t x) = ∑ g : G, g • x) →
    ∀ b : ι → B, Submodule.span A (Set.range b) = ⊤ →
    Good p A B := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi t ht b hb
  refine H A B hi t ht b hb fun z ↦ ?_
  unfold cut
  rw [minor_large t b _ _ (Nat.lt_succ_self _),mul_zero]

end ScottishTwenty.Shell
end
