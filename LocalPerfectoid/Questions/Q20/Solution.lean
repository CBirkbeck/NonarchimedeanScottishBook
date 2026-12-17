module
public import LocalPerfectoid.Questions.Q20.Integral

public import LocalPerfectoid.Questions.Q20.FixedApproximation
public import LocalPerfectoid.Questions.Q20.KummerTrace
public import LocalPerfectoid.Questions.Q20.FourierApprox
public import LocalPerfectoid.Questions.Q20.Applications
public import LocalPerfectoid.Questions.Q20.Mono
public import LocalPerfectoid.Questions.Q20.KummerPerfect
public import LocalPerfectoid.Questions.Q20.TameAction
public import LocalPerfectoid.Questions.Q20.WildCompletion
public import LocalPerfectoid.Questions.Q20.WildCyclic
public import LocalPerfectoid.Questions.Q20.PrimeAction
public import LocalPerfectoid.Questions.Q20.SwanLimit
public import LocalPerfectoid.Questions.Q20.PrimeSplit
public import LocalPerfectoid.Questions.Q20.Radical
public import LocalPerfectoid.Questions.Q20.RadicalFibres
public import LocalPerfectoid.Questions.Q20.TameGeneral
public import LocalPerfectoid.Questions.Q20.TameAny
public import LocalPerfectoid.Questions.Q20.TameFibres
public import LocalPerfectoid.Questions.Q20.Solvable
public import LocalPerfectoid.Questions.Q20.SolvableCover
public import LocalPerfectoid.Questions.Q20.SwanEquation
public import LocalPerfectoid.Questions.Q20.Quartic
public import LocalPerfectoid.Questions.Q20.ManySplittings
public import LocalPerfectoid.Questions.Q20.Family
public import LocalPerfectoid.Questions.Q20.SmallDegree
public import LocalPerfectoid.Questions.Q20.QuadraticPerfect
public import LocalPerfectoid.Questions.Q20.QuarticAny
public import LocalPerfectoid.Questions.Q20.TowerFamily
public import LocalPerfectoid.Questions.Q20.TraceOrbit
public import LocalPerfectoid.Questions.Q20.Doubled
public import LocalPerfectoid.Questions.Q20.Specialized
public import LocalPerfectoid.Questions.Q20.EtaleTest
public import LocalPerfectoid.Questions.Q20.CriticalPerfectoid
public import LocalPerfectoid.Questions.Q20.CriticalSeparated
public import LocalPerfectoid.Questions.Q20.SeparableDerivative
public import LocalPerfectoid.Questions.Q20.ShellRoots
public import LocalPerfectoid.Questions.Q20.OpenFixed
public import LocalPerfectoid.Questions.Q20.GramTest
public import LocalPerfectoid.Questions.Q20.LiftTarget
public import LocalPerfectoid.Questions.Q20.TargetCuts
public import LocalPerfectoid.Questions.Q20.NormTransfer
public import LocalPerfectoid.Questions.Q20.ShellDetect
public import LocalPerfectoid.Questions.Q20.ShellPB
public import LocalPerfectoid.Questions.Q20.NormalLift
public import LocalPerfectoid.Questions.Q20.OpenTopology
public import LocalPerfectoid.Questions.Q20.LaurentPrefix
public import LocalPerfectoid.Questions.Q20.LaurentBase
public import LocalPerfectoid.Questions.Q20.LaurentExact
public import LocalPerfectoid.Questions.Q20.ShellRadii
public import LocalPerfectoid.Questions.Q20.EtaleReduction
public import LocalPerfectoid.Questions.Q20.SwanGeneral
public import LocalPerfectoid.Questions.Q20.SwanOrdinary
public import LocalPerfectoid.Questions.Q20.UnramifiedCriterion
public import LocalPerfectoid.Questions.Q20.HausdorffCriterion
public import LocalPerfectoid.Questions.Q20.FiniteSwan
public import LocalPerfectoid.Questions.Q20.RadicalIdempotent
public import LocalPerfectoid.Questions.Q20.RadicalSwan
public import LocalPerfectoid.Questions.Q20.SwanFibers
public import LocalPerfectoid.Questions.Q20.OrdinaryExample
public import LocalPerfectoid.Questions.Q20.PassSwan
public import LocalPerfectoid.Questions.Q20.FiniteQuestion
public import LocalPerfectoid.Questions.Q20.SpecialCriterion
public import LocalPerfectoid.Questions.Q20.DiffAction
public import LocalPerfectoid.Questions.Q20.WildCriterion
public import LocalPerfectoid.Questions.Q20.ContentCompletion
public import LocalPerfectoid.Questions.Q20.RegularPermutation
public import LocalPerfectoid.Questions.Q20.ProjectiveSwan
public import LocalPerfectoid.Questions.Q20.TateDescent
public import LocalPerfectoid.Questions.Q20.SwanCriterion
public import LocalPerfectoid.Questions.Q20.IdealPowerClosure
public import LocalPerfectoid.Questions.Q20.TwentyDescentCover
public import LocalPerfectoid.Questions.Q20.TwentyImproved
public import LocalPerfectoid.Questions.Q20.TwentyImprovedQuotients
public import LocalPerfectoid.Questions.Q20.Challenge
public import LocalPerfectoid.Questions.Q20.TwentyMain
public import LocalPerfectoid.Questions.Q20.TwentyCollision

/-! # Problem 20: proofs of the statements in `Challenge.lean` -/

@[expose] public section
noncomputable section

namespace ScottishBook.Question20

theorem solution : Statement := by
  exact LocalPerfectoid.ScottishBook.problem20_charP

theorem split : SplitStatement := by
  intro p hp A _ _ _ _ _ _ _ _ B _ _ _ hs h w hw
  exact ScottishTwenty.Split.perfectoid_split p hs h w hw

theorem general : GeneralStatement := by
  intro p hp A _ _ _ _ _ _ _ _ B _ _ _ hs w hw
  exact LocalPerfectoid.ScottishBook.problem20 p A B hs w hw

end ScottishBook.Question20
end
