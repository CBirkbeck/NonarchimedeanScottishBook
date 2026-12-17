module

public import LocalPerfectoid.Questions.Q16.AtlasComparison
public import LocalPerfectoid.Questions.Q16.Quotient
public import LocalPerfectoid.Questions.Q16.AdicQuotient
public import LocalPerfectoid.Questions.Q16.Ambient
public import LocalPerfectoid.Questions.Q16.RelationCover
public import LocalPerfectoid.Questions.Q16.OpenPresentation
public import LocalPerfectoid.Questions.Q16.Coequalizer
public import LocalPerfectoid.Questions.Q16.ProSource
public import LocalPerfectoid.Questions.Q16.ProCriterion
public import LocalPerfectoid.Questions.Q16.OrbitColimit
public import LocalPerfectoid.Questions.Q16.GroupCriteria
public import LocalPerfectoid.Questions.Q16.PerfPresentation
public import LocalPerfectoid.Questions.Q16.ActualAction
public import LocalPerfectoid.Questions.Q16.SixteenAdvance
public import LocalPerfectoid.Questions.Q16.SixteenNextDescent
public import LocalPerfectoid.Questions.Q16.Challenge
public import LocalPerfectoid.Questions.Q16.SixteenMain

@[expose] public section
noncomputable section

universe u v
open Set Topology OnePoint ScottishSixteen

namespace ScottishBook.Question16

theorem solution : Statement.{u,v} := by
  exact @ScottishSixteen.kernel_obstruction

end ScottishBook.Question16
end
