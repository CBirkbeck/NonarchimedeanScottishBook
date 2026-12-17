module

public import LocalPerfectoid.Questions.Q25.Challenge
public import LocalPerfectoid.Questions.Q25.Permutation
public import LocalPerfectoid.Questions.Q25.Paths
public import LocalPerfectoid.Questions.Q25.Criterion
public import LocalPerfectoid.Questions.Q25.ArbitraryExtension
public import LocalPerfectoid.Questions.Q25.RegularModel
public import LocalPerfectoid.Questions.Q25.ClosureQuotient
public import LocalPerfectoid.Questions.Q25.DigitTest
public import LocalPerfectoid.Questions.Q25.FormalExtension
public import LocalPerfectoid.Questions.Q25.FormalFinal
public import LocalPerfectoid.Questions.Q25.PowerDomain
public import LocalPerfectoid.Questions.Q25.EqualChar
public import LocalPerfectoid.Questions.Q25.GaussRank
public import LocalPerfectoid.Questions.Q25.SolvePoly
public import LocalPerfectoid.Questions.Q25.MatrixLeft
public import LocalPerfectoid.Questions.Q25.SylowStep
public import LocalPerfectoid.Questions.Q25.Coordinates
public import LocalPerfectoid.Questions.Q25.GaussField
public import LocalPerfectoid.Questions.Q25.GaussDescent
public import LocalPerfectoid.Questions.Q25.KummerAttain
public import LocalPerfectoid.Questions.Q25.KummerSplit
public import LocalPerfectoid.Questions.Q25.KummerPoly
public import LocalPerfectoid.Questions.Q25.GaussStability
public import LocalPerfectoid.Questions.Q25.FiniteResidues
public import LocalPerfectoid.Questions.Q25.ModelCriterion
public import LocalPerfectoid.Questions.Q25.ModelResidue
public import LocalPerfectoid.Questions.Q25.AtlasCriterion
public import LocalPerfectoid.Questions.Q25.PeriodicAtlas
public import LocalPerfectoid.Questions.Q25.PerfectPeriodic
public import LocalPerfectoid.Questions.Q25.TildeCriterion
public import LocalPerfectoid.Questions.Q25.PathCover
public import LocalPerfectoid.Questions.Q25.DenseLift
public import LocalPerfectoid.Questions.Q25.LocalExistence
public import LocalPerfectoid.Questions.Q25.SeparateCovers
public import LocalPerfectoid.Questions.Q25.FieldWindows
public import LocalPerfectoid.Questions.Q25.FiniteCuts
public import LocalPerfectoid.Questions.Q25.LaurentFinite
public import LocalPerfectoid.Questions.Q25.AlgebraFinite
public import LocalPerfectoid.Questions.Q25.FiniteModel
public import LocalPerfectoid.Questions.Q25.NestedFinite
public import LocalPerfectoid.Questions.Q25.FiniteDynamics
public import LocalPerfectoid.Questions.Q25.StrongDensity
public import LocalPerfectoid.Questions.Q25.IntrinsicDynamics
public import LocalPerfectoid.Questions.Q25.RationalEventual
public import LocalPerfectoid.Questions.Q25.TwentyFivePoint
public import LocalPerfectoid.Questions.Q25.TwentyFiveComponents
public import LocalPerfectoid.Questions.Q25.TwentyFiveConductor
public import LocalPerfectoid.Questions.Q25.TwentyFiveSingular

public section
namespace ScottishBook.Question25

theorem solution : Statement := by
  intro I K _ _ _ _ F hfin hflat p _ _
  exact ScottishTwentyFive.Disc.problem25_point F hfin hflat p

end ScottishBook.Question25
