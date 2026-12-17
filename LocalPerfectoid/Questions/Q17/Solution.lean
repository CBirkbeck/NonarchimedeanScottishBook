module

public import LocalPerfectoid.Questions.Q17.Challenge
public import LocalPerfectoid.Questions.Q17.OtherNoetherian
public import LocalPerfectoid.Questions.Q17.OtherPerfectoid

/-! # Problem 17: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

open LocalPerfectoid.Maximal TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBook.Question17

private theorem failedContraction (A : Type) [NormedCommRing A] :
    LocalPerfectoid.Maximal.FailedContraction A → FailedContraction A := by
  rintro ⟨c, P, m, hm, hz, hn⟩
  exact ⟨c.nums, c.den, c.span, P, c.hden P, m, hm, hz, hn⟩

theorem stronglyNoetherian : StronglyNoetherian := by
  obtain ⟨A, rA, hD, hN, hU, hC, hT, hS, h⟩ :=
    LocalPerfectoid.Maximal.problem17_stronglyNoetherian
  exact ⟨A, rA, hD, hN, hU, hC, hT, hS, @failedContraction A rA h⟩

theorem perfectoid : Perfectoid := by
  intro p hp
  obtain ⟨A, rA, hD, hN, hU, hC, hT, hP, hF, h⟩ :=
    LocalPerfectoid.Maximal.problem17_perfectoid p
  exact ⟨A, rA, hD, hN, hU, hC, hT, hP, hF, @failedContraction A rA h⟩

end ScottishBook.Question17
end
