module

public import LocalPerfectoid.Questions.Q11.Challenge
public import LocalPerfectoid.Questions.Q11.ElevenMain
public import LocalPerfectoid.Questions.Q11.StrongSite

@[expose] public section
noncomputable section

open TauCeti ScottishEleven

namespace ScottishBook.Question11

theorem solution : Statement := by
  exact ScottishEleven.problem11

end ScottishBook.Question11
end
