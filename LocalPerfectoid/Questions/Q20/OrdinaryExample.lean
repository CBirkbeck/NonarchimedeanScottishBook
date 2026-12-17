module
public import LocalPerfectoid.Questions.Q20.FreeDouble
public import LocalPerfectoid.Questions.Q20.SequenceFields
public import LocalPerfectoid.Questions.Q20.SwanModule

/-! # A rank-two example distinguishing the two completions in Problem 20 -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber TauCeti.Perfectoid

/-- The algebra is reduced, finite free of rank two and has a Swan
seminormalization with non-Huber ordinary completion but perfectoid
uniform completion. -/
def RankTwoExample (p : ℕ) [Fact p.Prime] (A : Type) [NormedCommRing A]
    [IsTateRing A] : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C) (_ : Module.Finite A C),
    IsReduced C ∧ Nonempty ((A × A) ≃ₗ[A] C) ∧ ModuleFailure A C ∧
    ∃ (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)),
      SwanObject.Statement p w hw C

theorem rank_two_example (p : ℕ) [Fact p.Prime] {A K : Type}
    [NormedCommRing A] [CompleteSpace A] [IsTateRing A] [IsPerfectoidTateRing p A]
    [NormedField K] {π : K} (hπ : π ≠ 0) (hr : ‖π‖ < 1)
    (ρ : ℕ → A →+* K) (hρ : ∀ i a, ‖ρ i a‖ ≤ ‖a‖)
    (sep : ∀ a b : A, (∀ n, ρ n a = ρ n b) → a = b)
    (full : ∀ (x : ℕ → K) (C : ℝ), (∀ n, ‖x n‖ ≤ C) →
      ∃ a : A, (∀ n, ρ n a = x n) ∧ ‖a‖ ≤ C) :
    RankTwoExample p A := by
  obtain ⟨d, hd, _⟩ := full (fun n ↦ π ^ n) 1 (fun n ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr.le)
  have hreg (a : A) (ha : a * d = 0) : a = 0 := by
    apply sep
    intro i
    have h := congrArg (ρ i) ha
    rw [map_mul, hd, map_zero] at h
    rw [map_zero]
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hπ)
  let J := Ideal.span {d}
  let C := ↥(Double.ring A J)
  have : Module.Finite A C := Double.finite A J (Submodule.fg_span_singleton d)
  have : IsReduced A := IsPerfectoidTateRing.isReduced p
  have : IsReduced C := isReduced_of_injective (Double.ring A J).val Subtype.val_injective
  have hs := Laurent.perfectoid_swan (A := A) (p := p)
  obtain ⟨w, hw⟩ := exists_parameter A
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, Double.rank_two hreg,
    Double.failure hs ρ hρ sep full hπ hr hd, w, hw, swan_finite p A C w hw⟩

theorem module_failure_charP (p : ℕ) [Fact p.Prime] :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsUltrametricDist A) (_ : CompleteSpace A)
      (_ : IsTateRing A) (_ : IsPerfectoidTateRing p A) (_ : CharP A p),
      RankTwoExample p A := by
  obtain ⟨K, _, _, π, hπ, hr, A, _, _, _, _, _, _, ρ, hρ, sep, full⟩ := sequence_charP p
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    rank_two_example p hπ hr ρ hρ sep full⟩

theorem module_failure_charZero (p : ℕ) [Fact p.Prime] :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsUltrametricDist A) (_ : CompleteSpace A)
      (_ : IsTateRing A) (_ : IsPerfectoidTateRing p A) (_ : CharZero A),
      RankTwoExample p A := by
  obtain ⟨K, _, _, π, hπ, hr, A, _, _, _, _, _, _, ρ, hρ, sep, full⟩ := sequence_charZero p
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    rank_two_example p hπ hr ρ hρ sep full⟩

end ScottishTwenty.Ordinary
end
