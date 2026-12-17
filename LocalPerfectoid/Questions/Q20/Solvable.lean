module
public import LocalPerfectoid.Questions.Q20.Extension
public import LocalPerfectoid.Questions.Q20.TameAny
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Solvable

/-! # Swan completion for finite solvable group actions in residue characteristic p -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G]

include hp in
theorem generated {m : ℕ} (hcase : m.Prime ∨ m = 1) (hcard : Nat.card G = m) (g : G)
    (hg : g ^ m = 1)
    (hgen : ∀ x : G, x ∈ Subgroup.zpowers g) : Solved p G := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hi hs w hw
  let u := MulSemiringAction.toAlgHom A B g
  have hfix : ∀ b : B, u b = b → ∃ a, b = algebraMap A B a := by
    intro b hb
    have ht : Subgroup.zpowers g ≤ MulAction.stabilizer G b :=
      Subgroup.zpowers_le.mpr hb
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) b (fun x ↦ ht (hgen x))
    exact ⟨a, ha.symm⟩
  have hpow : ∀ b : B, u^[m] b = b := by
    intro b
    change (fun x ↦ g • x)^[m] b = b
    simp only [smul_iterate, hg, one_smul]
  have hm : 0 < m := hcase.elim Nat.Prime.pos (by rintro rfl; exact Nat.one_pos)
  by_cases he : p ∣ m
  · have hv : IsUnit (p : A) := by
      rw [hcard] at hu
      exact isUnit_of_dvd_unit (Nat.cast_dvd_cast he) hu
    have hm' : m.Prime := by
      exact (hcase.resolve_right (by rintro rfl; exact hp.out.not_dvd_one he))
    exact Tame.perfectoid_prime hv hs hi u hfix hm' hpow w hw
  exact Tame.perfectoid_tame_any hs hi u hfix hm
    (hp.out.coprime_iff_not_dvd.mpr he).symm hpow w hw

theorem solved (p : ℕ) [hp : Fact p.Prime] (G : Type) [Group G]
    [Finite G] [Group.IsSolvable G] : Solved p G := by
  induction h : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    subst n
    cases subsingleton_or_nontrivial G with
    | inl h =>
      exact generated (.inr rfl) (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩)
        (1 : G) (one_pow 1)
        (fun x ↦ by rw [Subsingleton.elim x 1]; exact Subgroup.one_mem _)
    | inr h =>
      by_cases hsimple : IsSimpleGroup G
      · have : IsMulCommutative G :=
          ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance⟩⟩
        have hprime : (Nat.card G).Prime := Group.is_simple_iff_prime_card.mp hsimple
        have : Fact (Nat.card G).Prime := ⟨hprime⟩
        have : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
        obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := G)
        exact generated (.inl hprime) rfl g pow_card_eq_one' hgen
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
      exact extension H (ih _ hs H rfl) (ih _ hq (G ⧸ H) rfl)

/-- A finite solvable group can have arbitrary stabilizers. No finiteness of the
integral extension, separatedness or completeness upstairs is assumed. -/
theorem perfectoid_order (G : Type) [Group G] [Finite G] [Group.IsSolvable G] {A B : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hu : IsUnit (Nat.card G : A)) (hi : Injective (algebraMap A B)) (hs : SwanSeminormal B)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw :=
  solved p G hu hi hs w hw

/-- A finite solvable group can have arbitrary stabilizers. No finiteness of the
integral extension, separatedness or completeness upstairs is assumed. -/
theorem perfectoid (G : Type) [Group G] [Finite G] [Group.IsSolvable G] {A B : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hu : IsUnit (p : A)) (hi : Injective (algebraMap A B)) (hs : SwanSeminormal B)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw :=
  solved p G (unit_nat hu Nat.card_pos) hi hs w hw

end ScottishTwenty.Solvable
end
