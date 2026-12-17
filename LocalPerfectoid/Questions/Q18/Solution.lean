module
public import LocalPerfectoid.Questions.Q18.PairTower

public import LocalPerfectoid.Questions.Q18.Challenge
public import LocalPerfectoid.Questions.Q18.Affinoid
public import LocalPerfectoid.Questions.Q18.Huber
public import LocalPerfectoid.Questions.Q18.Plus
public import LocalPerfectoid.Questions.Q18.Adic
public import LocalPerfectoid.Questions.Q18.LaurentSquare
public import LocalPerfectoid.Questions.Q18.Global
public import LocalPerfectoid.Questions.Q18.System
public import LocalPerfectoid.Questions.Q18.Joint
public import LocalPerfectoid.Questions.Q18.EtaleSystem
public import LocalPerfectoid.Questions.Q18.Dominance
public import LocalPerfectoid.Questions.Q18.AffineLocal
public import LocalPerfectoid.Questions.Q18.LocalModel
public import LocalPerfectoid.Questions.Q18.LiftTest
public import LocalPerfectoid.Questions.Q18.FrameCross
public import LocalPerfectoid.Questions.Q18.FullSystem
public import LocalPerfectoid.Questions.Q18.LocalLifts
public import LocalPerfectoid.Questions.Q18.Arbitrary
public import LocalPerfectoid.Questions.Q18.QuotientReduction
public import LocalPerfectoid.Questions.Q18.Varying
public import LocalPerfectoid.Questions.Q18.CofinalQuotient
public import LocalPerfectoid.Questions.Q18.CompletedFrames
public import LocalPerfectoid.Questions.Q18.Monodromy
public import LocalPerfectoid.Questions.Q18.UniformTrace
public import LocalPerfectoid.Questions.Q18.KernelTotal
public import LocalPerfectoid.Questions.Q18.OriginalTrace
public import LocalPerfectoid.Questions.Q18.TotalRing
public import LocalPerfectoid.Questions.Q18.VectorBundle
public import LocalPerfectoid.Questions.Q18.AnyPrime
public import LocalPerfectoid.Questions.Q18.EighteenTower
public import LocalPerfectoid.Questions.Q18.EighteenMain
public import LocalPerfectoid.Questions.Q18.EighteenEtale

/-! # Problem 18: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

open ScottishEighteen TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter

namespace ScottishBook.Question18

theorem solution : Statement := by
  exact @ScottishEighteen.perfectoid_iff_spectral

end ScottishBook.Question18
end
