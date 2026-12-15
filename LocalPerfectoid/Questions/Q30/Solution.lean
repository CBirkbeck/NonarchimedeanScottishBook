module

public import LocalPerfectoid.Questions.Q30.Ordinary
public import LocalPerfectoid.Questions.Q30.Noetherian
public import LocalPerfectoid.Questions.Q30.Difference
public import LocalPerfectoid.Questions.Q30.Point
public import LocalPerfectoid.Questions.Q30.Local
public import LocalPerfectoid.Questions.Q30.Expansion

public import LocalPerfectoid.Questions.Q30.ThirtyConstruction
public import LocalPerfectoid.Questions.Q30.Dense
public import LocalPerfectoid.Questions.Q30.ThirtyNextChart
public import LocalPerfectoid.Questions.Q30.ThirtyNextDifference
public import LocalPerfectoid.Questions.Q30.Challenge
public import LocalPerfectoid.Questions.Q30.ThirtyDual

@[expose] public section
noncomputable section

open ScottishThirty TauCeti TauCeti.ValuationSpectrum TauCeti.Huber Filter Topology

namespace ScottishBook.Question30

theorem solution : Statement := by
  exact @ScottishThirty.nonnoetherian_stalk_of_derivations

end ScottishBook.Question30
end
