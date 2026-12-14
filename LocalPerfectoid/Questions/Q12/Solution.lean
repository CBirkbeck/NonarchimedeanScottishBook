module

public import LocalPerfectoid.Questions.Q12.Challenge
public import LocalPerfectoid.Questions.Q12.InvariantSpectra

@[expose] public section
noncomputable section

universe u v
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology

namespace ScottishBook.Question12

theorem adicSpectrum : AdicSpectrum.{u,v} := by
  exact @LocalPerfectoid.ScottishBook.problem12_spa

theorem continuousSpectrum : ContinuousSpectrum.{u,v} := by
  exact @LocalPerfectoid.ScottishBook.problem12_cont

end ScottishBook.Question12
end
