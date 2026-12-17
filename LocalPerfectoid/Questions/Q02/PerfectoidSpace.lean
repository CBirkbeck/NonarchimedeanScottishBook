module

public import LocalPerfectoid.Questions.Q02.Sheafy
public import LocalPerfectoid.Questions.Q26.Challenge

/-!
# A perfectoid adic space with nonperfectoid affinoid presentation

Use the same definition of a perfectoid space as in the independent
statement of Question 26. This file needs no result from its solution.
-/

@[expose] public section
namespace ScottishBook.Question02

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open LocalPerfectoid.ScottishBook TopologicalSpace

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]

theorem affinoid_of_model {A : Type} [CommRing A] [TopologicalSpace A]
    {σ : K →+* A} {X : PreAdicSpace.{0}} (h : HasMixedModel p σ X) :
    Question26.IsPerfectoidAffinoid p X := by
  obtain ⟨B, r, _, _, u, a, i, t, c, s, _, Bplus, hB, Q, hQ, _, _, _, hp, hst, _, _, e⟩ := h
  exact ⟨B, r, u, a, i, c, s, t, hp, ⟨Bplus, hB⟩,
    isSheafyForEveryPresentation_of_isStablyUniform hB, Q, hQ, e⟩

/-- A complete stably uniform Tate domain whose adic spectrum is a
perfectoid space. The presentation is sheafy for every pair of definition,
and the ground ring fails perfectoidness at every prime. -/
def PerfectoidSpaceCounterexample (p : ℕ) [Fact p.Prime]
    (K : Type) [NontriviallyNormedField K] : Prop :=
  ∃ (A : Type) (_ : NormedCommRing A) (_ : IsDomain A) (_ : CharZero A)
    (_ : IsUltrametricDist A) (_ : CompleteSpace A) (_ : IsTateRing A)
    (σ : K →+* A), Isometry σ ∧ IsPseudoUniformizer (p : A) ∧
    IsUniform A ∧ IsStablyUniform A ∧ IsSheafyRing A ∧
    IsSheafyForEveryPresentation (powerBoundedSubring A) ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A) ∧
    (spa (powerBoundedSubring A)).Nonempty ∧ Nonempty (PairOfDefinition A) ∧
    ∀ P : PairOfDefinition A,
      Question26.IsPerfectoidSpace p
        (presentationLimitPreAdicSpace P (powerBoundedSubring A)
          (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
          P.le_powerBoundedSubring)

theorem SheafyCounterexampleOver.perfectoidSpace (h : SheafyCounterexampleOver p K) :
    PerfectoidSpaceCounterexample p K := by
  obtain ⟨A, r, d, ch, u, c, t, σ, hσ, hp, hu, hs, hsh, hplus, hn, hne, hcov⟩ := h
  refine ⟨A, r, d, ch, u, c, t, σ, hσ, hp, hu, hs, hsh, hplus, hn, hne,
    IsHuberRing.nonempty_pairOfDefinition, fun P ↦ ?_⟩
  obtain ⟨had, U, hU, _, hm⟩ := hcov P
  refine ⟨Fact.out, had, ?_⟩
  intro x
  have hx : x ∈ ⨆ i, U i := by rw [hU]; exact Set.mem_univ _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  refine ⟨U i, ?_, hi⟩
  let X := presentationLimitPreAdicSpace P (powerBoundedSubring A)
    (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
    P.le_powerBoundedSubring
  exact (PreAdicSpace.mem_propOpens_iff (X := X) (U := U i)
    (Question26.IsPerfectoidAffinoid p)).mpr (affinoid_of_model (hm i ⟨x, hi⟩))

theorem perfectoid_space_over [IsAlgClosed K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (hs : ‖(p : K)‖ < 1) : PerfectoidSpaceCounterexample p K :=
  (Toric.sheafy_over hs).perfectoidSpace

/-- Negative answer to the sheafy and stably uniform versions of
Question 2 over the p-adic complex numbers at every prime. -/
theorem negative_answer (p : ℕ) [Fact p.Prime] : PerfectoidSpaceCounterexample p ℂ_[p] :=
  (Toric.sheafy_Cp p).perfectoidSpace

end ScottishBook.Question02
end
