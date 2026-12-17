module

public import LocalPerfectoid.Questions.Q20.OperatorEmbedding
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Data.Fintype.Perm

/-! # One regular conjugacy class per prime power -/

@[expose] public section
noncomputable section
namespace ScottishTwenty

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Equiv Equiv.Perm

namespace Separation

/-- For prime-power order, some cycle already realizes the order of the
permutation. -/
lemma order_mem_cycleType {X : Type} [DecidableEq X] [Fintype X] (g : Perm X)
    (hg : IsPrimePow (orderOf g)) : orderOf g ∈ g.cycleType := by
  obtain ⟨q, m, hq, hm, he⟩ := (isPrimePow_nat_iff _).mp hg
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  by_contra hn
  have hd : orderOf g ∣ q ^ m := by
    rw [← lcm_cycleType, Multiset.lcm_dvd]
    intro k hk
    have hk' := dvd_of_mem_cycleType hk
    rw [← he] at hk'
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hk'
    have hne : j ≠ m + 1 := by
      rintro rfl
      exact hn (he ▸ hk)
    exact pow_dvd_pow _ (by omega)
  rw [← he] at hd
  exact (pow_lt_pow_right₀ hq.one_lt (Nat.lt_succ_self m)).not_ge
    (Nat.le_of_dvd (pow_pos hq.pos _) hd)

/-- A nonidentity regular translation has no fixed points and all its
cycles have the order of the translating element. -/
theorem regular_cycleType {G : Type} [Group G] [DecidableEq G] [Fintype G] (g : G)
    (hg : g ≠ 1) :
    (MulAction.toPermHom G G g).cycleType =
      Multiset.replicate (Fintype.card G / orderOf g) (orderOf g) := by
  let f := MulAction.toPermHom G G
  have hf : Injective f := MulAction.toPerm_injective
  have hd : (f g).supportFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [mem_supportFinset_iff]
    change g * x ≠ x
    exact fun e ↦ hg (mul_right_cancel (e.trans (one_mul _).symm))
  have he (k : ℕ) (hk : k ∈ (f g).cycleType) : k = orderOf g := by
    apply Nat.dvd_antisymm
    · rw [← orderOf_injective f hf]
      exact dvd_of_mem_cycleType hk
    obtain ⟨c, t, h, hd, hc, hk'⟩ := mem_cycleType_iff.mp hk
    have hc' : orderOf c = k := hc.orderOf.trans hk'
    obtain ⟨x, hx, _⟩ := hc
    have htx : t x = x := (hd x).resolve_left hx
    have hx' : (f (g ^ k)) x = x := by
      rw [map_pow, h, hd.commute.mul_pow, ← hc', pow_orderOf_eq_one, one_mul]
      exact pow_apply_eq_self_of_apply_eq_self htx _
    apply orderOf_dvd_of_pow_eq_one
    exact mul_right_cancel (show g ^ k * x = 1 * x from hx'.trans (one_mul _).symm)
  have H : (f g).cycleType = Multiset.replicate (f g).cycleType.card (orderOf g) :=
    Multiset.eq_replicate.mpr ⟨rfl, he⟩
  have hm := sum_cycleType (f g)
  rw [hd, Finset.card_univ, H, Multiset.sum_replicate, smul_eq_mul] at hm
  change (f g).cycleType = _
  rw [← hm, Nat.mul_div_cancel _ (orderOf_pos g)]
  exact H

end Separation

open Separation
namespace SwanObject

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    {w : powerBoundedSubring A} {hw : IsPseudoUniformizer (w : A)}

/-- At level n it suffices to check, for each prime power k ≤ n, one
permutation of n! letters consisting entirely of k-cycles. The larger
symmetric group acts on the coinduced algebra. -/
theorem finite_iff_regular :
    FiniteCase p w hw ↔ ∀ n k : ℕ, k ≤ n → IsPrimePow k →
      ∃ s : Perm (Perm (Fin n)), s.cycleType = Multiset.replicate (n.factorial / k) k ∧
        OperatorCase p w s := by
  constructor
  · intro h n k _ hk
    obtain ⟨s, hs⟩ := (exists_with_cycleType_iff (Perm (Fin n))
      (m := Multiset.replicate (n.factorial / k) k)).mpr (by
        refine ⟨?_, ?_⟩
        · rw [Fintype.card_perm, Fintype.card_fin, Multiset.sum_replicate, smul_eq_mul]
          exact Nat.div_mul_le_self _ _
        · intro a ha
          rw [(Multiset.mem_replicate.mp ha).2]
          exact hk.one_lt)
    refine ⟨s, hs, ?_⟩
    intro B _ _ _ _ _ _ hi hB
    have h' := (Ordered.finite_group_iff.mp
      (Ordered.symmetric_iff.mpr (finite_iff_symmetric.mp h))) (Perm (Perm (Fin n)))
    exact (perfectoid_iff_fibre (p := p) (G := Perm (Perm (Fin n))) hi w hw).mp
      (h' B hi hB) s
  intro H
  apply (finite_iff_prime_powers (p := p) (hw := hw)).mpr
  intro n g hg
  have hn : orderOf g ≤ n := by
    simpa only [Fintype.card_fin] using
      (le_card_supportFinset_of_mem_cycleType (order_mem_cycleType g hg)).trans
        (Finset.card_le_univ _)
  obtain ⟨s, hs, ht⟩ := H n _ hn hg
  apply OperatorCase.of_embedding (MulAction.toPermHom (Perm (Fin n)) (Perm (Fin n)))
    MulAction.toPerm_injective
  apply ht.of_conj
  rw [isConj_iff_cycleType_eq, hs, regular_cycleType g, Fintype.card_perm, Fintype.card_fin]
  exact fun he ↦ hg.one_lt.ne (orderOf_eq_one_iff.mpr he).symm

end SwanObject

end ScottishTwenty
end
