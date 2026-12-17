module

public import LocalPerfectoid.Questions.Q32.AnyRadius

public import LocalPerfectoid.Questions.Q32.Challenge
public import LocalPerfectoid.Questions.Q32.IndMain32
public import LocalPerfectoid.Questions.Q32.Polyradius
public import LocalPerfectoid.Questions.Q32.WeightedDescent
public import LocalPerfectoid.Questions.Q32.AnalyticTranslationMixed
public import LocalPerfectoid.Questions.Q32.NilResults
public import LocalPerfectoid.Questions.Q32.Desc32Principal
public import LocalPerfectoid.Questions.Q32.Quot32AllFinite
public import LocalPerfectoid.Questions.Q32.Desc32Tor
public import LocalPerfectoid.Questions.Q32.Desc32Oka
public import LocalPerfectoid.Questions.Q32.Desc32Affinoid
public import LocalPerfectoid.Questions.Q32.IndWeier32Original

/-! # Problem 32: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor
open LocalPerfectoid.ScottishBook LocalPerfectoid.ScottishBook.Desc32
  LocalPerfectoid.ScottishBook.Ind32

namespace ScottishBook.Question32

theorem solution : Statement := by
  simpa only [Statement, StrictAffinoid, TauCeti.isAffinoidAlgebra_iff]
    using (@LocalPerfectoid.ScottishBook.problem32)

theorem anyRadius : AnyRadius := @problem32_any_radius

end ScottishBook.Question32
end

#check LocalPerfectoid.ScottishBook.problem32_quotient
#check LocalPerfectoid.ScottishBook.problem32_charts
