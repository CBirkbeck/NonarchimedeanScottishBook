module
public import LocalPerfectoid.Questions.Q20.SequenceBase
public import LocalPerfectoid.Shared.TameModel
public import Mathlib.NumberTheory.Padics.Complex

/-! # Bounded sequence rings in both characteristics -/

@[expose] public section
noncomputable section

namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber TauCeti.Perfectoid

private theorem field_perfectoid (p : ℕ) [hp : Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (h : ‖(p : K)‖ < 1) : IsPerfectoidTateRing p K := by
  obtain ⟨π, hπ, h1, hpπ⟩ : ∃ π : K, π ≠ 0 ∧ ‖π‖ < 1 ∧ (π ^ p = (p : K) ∨ (p : K) = 0) := by
    by_cases hz : (p : K) = 0
    · obtain ⟨π, h0, h1⟩ := NormedField.exists_norm_lt_one K
      exact ⟨π, norm_pos_iff.mp h0, h1, .inr hz⟩
    obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (p : K) hp.out.pos
    refine ⟨π, fun h0 ↦ hz (by rw [← hπ, h0, zero_pow hp.out.ne_zero]), ?_, .inl hπ⟩
    rw [← hπ, norm_pow] at h
    exact lt_of_not_ge fun h1 ↦ h.not_ge (one_le_pow₀ h1)
  let u : powerBoundedSubring K :=
    ⟨π, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one h1.le)⟩
  refine IsPerfectoidTateRing.of_forall_exists_pow_eq u
    (isPseudoUniformizer_iff_norm_lt_one.mpr ⟨hπ, h1⟩) ?_
    (fun x ↦ IsAlgClosed.exists_pow_nat_eq (x : K) hp.out.pos)
  rcases hpπ with he | hz
  · exact dvd_of_eq (Subtype.ext (by simpa [u] using he))
  · rw [show (p : powerBoundedSubring K) = 0 from Subtype.ext (by simp [hz])]
    exact dvd_zero _

open scoped ScottishBookTame.Model

theorem sequence_charP (p : ℕ) [hp : Fact p.Prime] :
    ∃ (K : Type) (_ : NormedField K) (_ : CharP K p) (π : K), π ≠ 0 ∧ ‖π‖ < 1 ∧
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsUltrametricDist A) (_ : CompleteSpace A)
      (_ : IsTateRing A) (_ : IsPerfectoidTateRing p A) (_ : CharP A p) (ρ : ℕ → A →+* K),
    (∀ n a, ‖ρ n a‖ ≤ ‖a‖) ∧
    (∀ a b, (∀ n, ρ n a = ρ n b) → a = b) ∧
    ∀ (x : ℕ → K) (C : ℝ), (∀ n, ‖x n‖ ≤ C) → ∃ a : A, (∀ n, ρ n a = x n) ∧ ‖a‖ ≤ C := by
  let K := ScottishBookTame.Model.K p
  have : IsPerfectoidTateRing p K := field_perfectoid p K
    (by rw [CharP.cast_eq_zero K p, norm_zero]; exact zero_lt_one)
  obtain ⟨π, h0, h1, A, _, _, _, _, _, ρ, hρ, sep, full⟩ := sequence_base p K
  have : Nontrivial A := (ρ 0).domain_nontrivial
  have hA : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (sep _ _ fun n ↦ by rw [map_natCast, map_zero, CharP.cast_eq_zero K p])
  exact ⟨K, inferInstance, inferInstance, π, h0, h1, A, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hA, ρ, hρ, sep, full⟩

theorem sequence_charZero (p : ℕ) [hp : Fact p.Prime] :
    ∃ (K : Type) (_ : NormedField K) (_ : CharZero K) (π : K), π ≠ 0 ∧ ‖π‖ < 1 ∧
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsUltrametricDist A) (_ : CompleteSpace A)
      (_ : IsTateRing A) (_ : IsPerfectoidTateRing p A) (_ : CharZero A) (ρ : ℕ → A →+* K),
    (∀ n a, ‖ρ n a‖ ≤ ‖a‖) ∧
    (∀ a b, (∀ n, ρ n a = ρ n b) → a = b) ∧
    ∀ (x : ℕ → K) (C : ℝ), (∀ n, ‖x n‖ ≤ C) → ∃ a : A, (∀ n, ρ n a = x n) ∧ ‖a‖ ≤ C := by
  have : IsPerfectoidTateRing p ℂ_[p] := field_perfectoid p ℂ_[p] (by
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends,
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))]
    exact (PadicAlgCl.norm_extends p p).trans_lt Padic.norm_p_lt_one)
  obtain ⟨π, h0, h1, A, _, _, _, _, _, ρ, hρ, sep, full⟩ := sequence_base p ℂ_[p]
  exact ⟨ℂ_[p], inferInstance, inferInstance, π, h0, h1, A, inferInstance, inferInstance,
    inferInstance,
    inferInstance, inferInstance, (ρ 0).charZero, ρ, hρ, sep, full⟩

end ScottishTwenty.Ordinary
end
