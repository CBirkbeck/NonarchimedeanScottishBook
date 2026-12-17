module

public import LocalPerfectoid.Questions.Q12.Challenge
public import LocalPerfectoid.Questions.Q12.InvariantSpectra

/-! # Problem 12: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

universe u v
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology

namespace ScottishBook.Question12

theorem adicSpectrum : AdicSpectrum.{u, v} := by
  intro A _ _ _ _ G _ _ _ _ P _
  have hplus : integralInvariants G P.plus = (invariantPair G P).plus :=
    (TauCeti.Huber.invariantPair_plus (G := G) P).symm
  rw [hplus]
  exact LocalPerfectoid.ScottishBook.problem12_spa A G P

theorem continuousSpectrum : ContinuousSpectrum.{u, v} := by
  exact @LocalPerfectoid.ScottishBook.problem12_cont

end ScottishBook.Question12
end
