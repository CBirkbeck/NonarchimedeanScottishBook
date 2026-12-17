module
public import LocalPerfectoid.Questions.Q20.RegularPermutation
public import LocalPerfectoid.Questions.Q20.SolvableAny
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # Testing the finite problem on simple groups with one repeated cycle length -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Equiv Equiv.Perm

namespace Separation
variable {α : Type} [DecidableEq α] [Fintype α]

/-- Doubling gives an even permutation without introducing fixed points. -/
def twice : Perm α →* alternatingGroup (α ⊕ α) where
  toFun g := ⟨g.sumCongr g, by rw [mem_alternatingGroup, sign_sumCongr, Int.units_mul_self]⟩
  map_one' := Subtype.ext (Equiv.ext (fun i ↦ by cases i <;> rfl))
  map_mul' g h := Subtype.ext (sumCongr_mul g g h h).symm

lemma twice_injective : Injective (twice (α := α)) := by
  intro g h he
  ext x
  exact Sum.inl.inj (congrArg (fun s : alternatingGroup (α ⊕ α) ↦ s.val (.inl x)) he)

end Separation

open Separation
namespace SwanObject

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    {w : powerBoundedSubring A} {hw : IsPseudoUniformizer (w : A)}

private lemma small {n : ℕ} (hn : n ≤ 4) :
    Ordered.groupCase p w hw (Perm (Fin n)) := by
  have := Equiv.Perm.isSolvable (α := Fin n) (by rwa [Nat.card_fin])
  intro D _ _ _ _ _ _ hi hs
  exact Solvable.perfectoid_any (Perm (Fin n)) hi hs w hw

/-- At a fixed base it suffices to test simple alternating groups on
two copies of the regular permutation set. Only one operator for each
prime power up to n needs to be checked. -/
theorem finite_iff_doubled :
    FiniteCase p w hw ↔ ∀ n k : ℕ, 5 ≤ n → k ≤ n → IsPrimePow k →
      ∃ s : Perm (Perm (Fin n)), s.cycleType = Multiset.replicate (n.factorial / k) k ∧
        OperatorCase p w (twice s) := by
  constructor
  · intro h n k _ hk he
    obtain ⟨s, hs, _⟩ := (finite_iff_regular.mp h) n k hk he
    refine ⟨s, hs, ?_⟩
    intro B _ _ _ _ _ _ hi hB
    let G := ↥(alternatingGroup (Perm (Fin n) ⊕ Perm (Fin n)))
    have h' := (Ordered.finite_group_iff.mp
      (Ordered.symmetric_iff.mpr (finite_iff_symmetric.mp h))) G
    exact (perfectoid_iff_fibre (p := p) (G := G) hi w hw).mp
      (h' B hi hB) (twice s)
  intro H
  apply (finite_iff_prime_powers (p := p) (hw := hw)).mpr
  intro n g hg
  by_cases hn : n ≤ 4
  · exact (groupCase_iff_prime_powers.mp (small (p := p) (hw := hw) hn)) g hg
  have hk : orderOf g ≤ n := by
    simpa only [Fintype.card_fin] using
      (le_card_supportFinset_of_mem_cycleType (order_mem_cycleType g hg)).trans
        (Finset.card_le_univ _)
  obtain ⟨s, hs, ht⟩ := H n _ (Nat.lt_of_not_ge hn) hk hg
  have ht' := OperatorCase.of_embedding twice twice_injective ht
  apply OperatorCase.of_embedding (MulAction.toPermHom (Perm (Fin n)) (Perm (Fin n)))
    MulAction.toPerm_injective
  apply ht'.of_conj
  rw [isConj_iff_cycleType_eq, hs, regular_cycleType g, Fintype.card_perm, Fintype.card_fin]
  exact fun he ↦ hg.one_lt.ne (orderOf_eq_one_iff.mpr he).symm

/-- The test is on a fixed perfectoid base, without enlarging its scalars. -/
theorem finite_iff_alternating :
    FiniteCase p w hw ↔ ∀ n : ℕ, 5 ≤ n →
      Ordered.groupCase p w hw (alternatingGroup (Fin n ⊕ Fin n)) := by
  constructor
  · intro h n _
    exact (Ordered.finite_group_iff.mp
      (Ordered.symmetric_iff.mpr (finite_iff_symmetric.mp h))) _
  intro h
  apply finite_iff_prime_powers.mpr
  intro n g hg
  by_cases hn : n ≤ 4
  · exact (groupCase_iff_prime_powers.mp (small (p := p) (hw := hw) hn)) g hg
  apply OperatorCase.of_embedding twice twice_injective
  intro B _ _ _ _ _ _ hi hB
  exact (perfectoid_iff_fibre (p := p) (G := alternatingGroup (Fin n ⊕ Fin n)) hi w hw).mp
    (h n (Nat.lt_of_not_ge hn) B hi hB) (twice g)

theorem finite_iff_simple :
    FiniteCase p w hw ↔
      ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G], Ordered.groupCase p w hw G := by
  constructor
  · intro h G _ _ _
    exact (Ordered.finite_group_iff.mp
      (Ordered.symmetric_iff.mpr (finite_iff_symmetric.mp h))) G
  intro h
  apply finite_iff_alternating.mpr
  intro n hn
  have := alternatingGroup.isSimpleGroup (α := Fin n ⊕ Fin n) (by
    rw [Nat.card_sum, Nat.card_fin]
    exact hn.trans (Nat.le_add_right _ _))
  exact h _

end SwanObject
end ScottishTwenty
end
