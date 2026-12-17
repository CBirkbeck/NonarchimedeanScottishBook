module
public import LocalPerfectoid.Questions.Q20.ExtensionAny
public import LocalPerfectoid.Questions.Q20.PrimeCase
public import LocalPerfectoid.Questions.Q20.Solvable

/-! # Solvable actions without any group order hypothesis -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G]

include hp in
theorem base_any [Finite G] (hg : (Nat.card G).Prime ∨ Nat.card G = 1) : SolvedAny p G := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hs w hw
  exact Vertical.prime_or_one (p := p) w hw G hg B hi hs

theorem solved_any (p : ℕ) [hp : Fact p.Prime] (G : Type) [Group G]
    [Finite G] [Group.IsSolvable G] : SolvedAny p G := by
  induction h : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    subst n
    cases subsingleton_or_nontrivial G with
    | inl h =>
      exact base_any (G := G) (.inr (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩))
    | inr h =>
      by_cases hsimple : IsSimpleGroup G
      · have : IsMulCommutative G :=
          ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance⟩⟩
        have hprime : (Nat.card G).Prime := Group.is_simple_iff_prime_card.mp hsimple
        exact base_any (G := G) (.inl hprime)
      have hproper : ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
        by_contra hh
        apply hsimple
        constructor
        intro H hH
        by_cases he : H = ⊥
        · exact .inl he
        exact .inr (by_contra fun htop ↦ hh ⟨H, hH, he, htop⟩)
      obtain ⟨H, hN, hl, hu⟩ := hproper
      have h₁ := Subgroup.one_lt_index_of_ne_top hu
      have h₂ := H.one_lt_card_iff_ne_bot.mpr hl
      have hs : Nat.card H < Nat.card G := by
        simpa only [one_mul, H.index_mul_card] using
          Nat.mul_lt_mul_of_pos_right h₁ (Nat.card_pos (α := H))
      have hq : Nat.card (G ⧸ H) < Nat.card G := by
        rw [← H.index_eq_card]
        simpa only [mul_one, H.index_mul_card] using
          Nat.mul_lt_mul_of_pos_left h₂ (lt_trans Nat.zero_lt_one h₁)
      let _ := Fintype.ofFinite G
      exact extension_any H (ih _ hs H rfl) (ih _ hq (G ⧸ H) rfl)

/-- A finite solvable group can have arbitrary stabilizers. No finiteness of the
integral extension, separatedness or completeness upstairs is assumed. -/
theorem perfectoid_any (G : Type) [Group G] [Finite G] [Group.IsSolvable G] {A B : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hi : Injective (algebraMap A B)) (hs : SwanSeminormal B)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw :=
  solved_any p G hi hs w hw

end ScottishTwenty.Solvable
end
