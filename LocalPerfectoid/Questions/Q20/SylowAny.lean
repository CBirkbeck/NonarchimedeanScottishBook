module
public import LocalPerfectoid.Questions.Q20.FixedAny

/-! # Reduction of perfectoid completion to the Sylow-fixed algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℕ} [hp : Fact p.Prime] {A B G : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (H : Subgroup G) (hi : Injective (algebraMap A B))
    (hs : SwanSeminormal B) (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A))
local notation "C" => FixedPoints.subalgebra A B H



private theorem solvable_pgroup (K : Type) [Group K] [Finite K] (hK : IsPGroup p K) :
    Group.IsSolvable K := by
  induction h : Nat.card K using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    subst n
    cases subsingleton_or_nontrivial K with
    | inl h => infer_instance
    | inr h =>
      let Z := Subgroup.center K
      have hz : 1 < Nat.card Z := Z.one_lt_card_iff_ne_bot.mpr hK.bot_lt_center.ne'
      have hq : Nat.card (K ⧸ Z) < Nat.card K := by
        rw [←Z.index_eq_card]
        simpa only [mul_one,Z.index_mul_card] using
          Nat.mul_lt_mul_of_pos_left hz Z.index_pos
      have : Group.IsSolvable (K ⧸ Z) := ih _ hq _ (hK.to_quotient Z) rfl
      exact Group.isSolvable_of_subgroup_quotient Z

include hi hs in
/-- For a fixed extension with finite group action, it suffices to
check perfectoidness of the completion of the fixed algebra for one
Sylow subgroup, with no assumption of normality. -/
theorem perfectoid_iff_sylow (P : Sylow p G) :
    PerfectoidCompletion B w p hw ↔
      PerfectoidCompletion (FixedPoints.subalgebra A B (P : Subgroup G)) w p hw := by
  have : Group.IsSolvable (P : Subgroup G) := solvable_pgroup P P.isPGroup
  exact perfectoid_iff_fixed (P : Subgroup G) hi hs w hw


theorem solvedAny_iff_sylow (P : Sylow p G) :
    SolvedAny p G ↔
      ∀ {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
        [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
        [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
        [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G],
        Injective (algebraMap A B) → SwanSeminormal B →
        ∀ (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)),
          PerfectoidCompletion (FixedPoints.subalgebra A B (P : Subgroup G)) w p hw := by
  constructor
  · intro h A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hs w hw
    exact (perfectoid_iff_sylow hi hs w hw P).mp (h hi hs w hw)
  · intro h A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hs w hw
    exact (perfectoid_iff_sylow hi hs w hw P).mpr (h hi hs w hw)

end ScottishTwenty.Solvable
end
