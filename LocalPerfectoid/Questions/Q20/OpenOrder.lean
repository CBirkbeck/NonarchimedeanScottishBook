module
public import LocalPerfectoid.Questions.Q20.OpenFixed
public import LocalPerfectoid.Questions.Q20.RankZero

/-! # Invariants on every algebra over the open stratum -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Function TensorProduct TauCeti TauCeti.Huber TauCeti.Perfectoid

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    (S : Type) [CommRing S] [Algebra A S] {d : A}

include hp in
/-- Neither a topology on the target nor regularity of the parameter is needed. -/
theorem open_nat_unit (hd : (p : A) ∣ d) (hu : IsUnit (algebraMap A S d))
    {n : ℕ} (hn : 0 < n) : IsUnit (n : S) := by
  have hpu : IsUnit (p : S) := by
    rw [← map_natCast (algebraMap A S)]
    obtain ⟨a, ha⟩ := hd
    rw [ha, map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  have : IsIntegralPerfectoid p (powerBoundedSubring A) :=
    (isRingOfIntegralElements_powerBoundedSubring A).isIntegralPerfectoid
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : p ∣ n
    · obtain ⟨k, rfl⟩ := h
      have hk := Nat.pos_of_mul_pos_left hn
      have hlt := Nat.mul_lt_mul_of_pos_right hp.out.one_lt hk
      rw [one_mul] at hlt
      rw [Nat.cast_mul]
      exact hpu.mul (ih k hlt hk)
    · let f := (algebraMap A S).comp (powerBoundedSubring A).subtype
      rw [← map_natCast f]
      exact (Tame.unit_order hn (hp.out.coprime_iff_not_dvd.mpr h).symm).map f

variable {B : Type} [CommRing B] [Algebra A B] (G : Type) [Group G] [Fintype G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hi : Injective (algebraMap A B))
    (hd : (p : A) ∣ d) (hu : IsUnit (algebraMap A S d))

include hp hi hd hu G

theorem open_faithful : Injective (algebraMap S (S ⊗[A] B)) :=
  tensor_faithful G S hi (open_nat_unit p S hd hu Fintype.card_pos)

theorem open_action :
    ∃ (_ : MulSemiringAction G (S ⊗[A] B)) (_ : SMulCommClass G S (S ⊗[A] B))
      (_ : Algebra.IsInvariant S (S ⊗[A] B) G), Injective (algebraMap S (S ⊗[A] B)) ∧
      ∀ (g : G) (s : S) (b : B), g • (s ⊗ₜ[A] b) = s ⊗ₜ[A] (g • b) :=
  open_fixed G S hi (open_nat_unit p S hd hu Fintype.card_pos)

end ScottishTwenty.Shell
end
