module

public import LocalPerfectoid.Questions.Q17.Challenge
public import LocalPerfectoid.Questions.Q17.OtherNoetherian
public import LocalPerfectoid.Questions.Q17.OtherPerfectoid

@[expose] public section
noncomputable section

open LocalPerfectoid.Maximal TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBook.Question17

theorem stronglyNoetherian : StronglyNoetherian := by
  exact LocalPerfectoid.Maximal.problem17_stronglyNoetherian

theorem perfectoid : Perfectoid := by
  exact LocalPerfectoid.Maximal.problem17_perfectoid

end ScottishBook.Question17
end
