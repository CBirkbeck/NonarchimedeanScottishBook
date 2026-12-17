module
public import LocalPerfectoid.Questions.Q22.Integral

public import LocalPerfectoid.Questions.Q22.Challenge
public import LocalPerfectoid.Questions.Q22.FinitePreservation
public import LocalPerfectoid.Questions.Q22.TiltFinite
public import LocalPerfectoid.Shared.FiniteReflection

@[expose] public section
noncomputable section

universe u v
open TauCeti.Huber TauCeti.Perfectoid TauCeti.Perfectoid.uniformTilt

namespace ScottishBook.Question22

theorem solution : Statement.{u,v} := by
  exact @LocalPerfectoid.ScottishBook.problem22

end ScottishBook.Question22
end
