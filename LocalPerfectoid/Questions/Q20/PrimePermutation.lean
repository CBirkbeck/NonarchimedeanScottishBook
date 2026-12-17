module

public import LocalPerfectoid.Questions.Q20.PrimeDifference
public import LocalPerfectoid.Questions.Q20.FiniteQuestion
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Testing the finite Swan question at prime-power permutations -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Separation

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    {w : powerBoundedSubring A} {hw : IsPseudoUniformizer (w : A)}

namespace Separation

/-- The single-operator test for every Swan algebra with the given
invariant ring and specified action. -/
def OperatorCase (p : ℕ) {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] (w : powerBoundedSubring A) {G : Type} [Group G] (g : G) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G],
    Injective (algebraMap A B) → SwanSeminormal B → DifferenceAt p w B g

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] hp in
lemma OperatorCase.of_conj {G : Type} [Group G] {g h : G} (hg : OperatorCase p w g)
    (he : IsConj g h) : OperatorCase p w h := by
  intro B _ _ _ _ _ _ hi hs
  exact (hg B hi hs).of_conj he

theorem groupCase_iff_prime_powers {G : Type} [Group G] [Fintype G] :
    Ordered.groupCase p w hw G ↔ ∀ g : G, IsPrimePow (orderOf g) → OperatorCase p w g := by
  constructor
  · intro h g _ B _ _ _ _ _ _ hi hs
    exact (perfectoid_iff_fibre (p := p) (G := G) hi w hw).mp (h B hi hs) g
  intro h B _ _ _ _ _ _ hi hs
  apply (perfectoid_iff_fibre (p := p) (G := G) hi w hw).mpr
  exact (fibreTest_iff_prime_powers (p := p) (G := G) (w := w) (B := B)).mpr fun g hg ↦
    h g hg B hi hs

end Separation

namespace SwanObject

/-- At a fixed perfectoid base the full finite question is
equivalent to checking one fixed-point ideal at a time, on permutations
of prime power order. -/
theorem finite_iff_prime_powers :
    FiniteCase p w hw ↔ ∀ n : ℕ, ∀ g : Equiv.Perm (Fin n),
      IsPrimePow (orderOf g) → OperatorCase p w g := by
  rw [finite_iff_symmetric]
  exact forall_congr' fun _ ↦ groupCase_iff_prime_powers (hw := hw)

/-- An arbitrary choice of one permutation for each prime-power cycle
type suffices. -/
theorem finite_iff_cycle_types
    (R : ∀ n : ℕ, Set (Equiv.Perm (Fin n)))
    (cover : ∀ n : ℕ, ∀ g : Equiv.Perm (Fin n), IsPrimePow (orderOf g) →
      ∃ h ∈ R n, h.cycleType = g.cycleType) :
    FiniteCase p w hw ↔ ∀ n : ℕ, ∀ h ∈ R n, OperatorCase p w h := by
  constructor
  · intro H n h _ B _ _ _ _ _ _ hi hs
    exact (perfectoid_iff_fibre (p := p) (G := Equiv.Perm (Fin n)) hi w hw).mp
      ((finite_iff_symmetric.mp H) n B hi hs) h
  intro H
  apply (finite_iff_prime_powers (hw := hw)).mpr
  intro n g hg
  obtain ⟨h, hr, he⟩ := cover n g hg
  exact (H n h hr).of_conj (Equiv.Perm.isConj_iff_cycleType_eq.mpr he)

end SwanObject

end ScottishTwenty
end
