module

public import LocalPerfectoid.Questions.Q26.TwentySixPerfectoid
public import LocalPerfectoid.Questions.Q26.TwentySixField
public import LocalPerfectoid.Questions.Q26.TwentySixLift
public import LocalPerfectoid.Questions.Q26.TwentySixSections
public import LocalPerfectoid.Questions.Q26.TwentySixSheaf
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Spectral

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

open CategoryTheory TopologicalSpace TauCeti
namespace ScottishTwentySix
universe u

/-- The ordinary sheaf of analytic rings, forgetting commutativity only
for the input type of Mathlib's category of sheaves of modules. -/
abbrev analyticRing (X : AdicSpace.{u}) : TopCat.Sheaf RingCat.{u} X.obj.toTopCat :=
  (sheafCompose (Opens.grothendieckTopology X.obj.toTopCat)
    (forget₂ CommRingCat.{u} RingCat.{u})).obj (structureSheaf X.obj X.property)

/-- The abelian sheaf underlying a module over the analytic structure sheaf. -/
abbrev abelianSheaf {X : AdicSpace.{u}} (M : SheafOfModules.{u} (analyticRing X)) :
    TopCat.Sheaf AddCommGrpCat.{u} X.obj.toTopCat :=
  (SheafOfModules.toSheaf _).obj M

end ScottishTwentySix
namespace ScottishBookQuestions
open ScottishTwentySix

/-- Problem 26 in a stronger form, asking for acyclicity of every locally
finitely presented module on a quasi-compact perfectoid space that is not
affinoid. -/
def Question26 : Prop :=
  ∃ (p : ℕ) (X : AdicSpace.{0}), IsPerfectoidSpace p X.obj ∧
    CompactSpace X.obj ∧ ¬ X.obj.isAffinoid ∧
    ∀ M : SheafOfModules.{0} (analyticRing X), M.IsFinitePresentation →
      ∀ n : ℕ, Subsingleton (Sheaf.H.{0} (abelianSheaf M) (n + 1))

end ScottishBookQuestions
end
