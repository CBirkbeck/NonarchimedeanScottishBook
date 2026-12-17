module

public import LocalPerfectoid.Questions.Q08.Challenge
public import LocalPerfectoid.Shared.OtherProblem8

/-! # Problem 8: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

universe v
open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition
  TauCeti.ValuationSpectrum Opposite LocalPerfectoid.IntegralChoice

namespace ScottishBook.Question08

theorem sheafiness : Sheafiness.{v} := by
  exact @LocalPerfectoid.IntegralChoice.problem8_sheafy

theorem stableUniformity : StableUniformity.{v} := by
  exact @LocalPerfectoid.IntegralChoice.problem8_stablyUniform

end ScottishBook.Question08
end
