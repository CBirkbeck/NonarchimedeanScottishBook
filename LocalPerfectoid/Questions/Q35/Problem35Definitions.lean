module

public import LocalPerfectoid.Questions.Q35.GluedDisc
public import LocalPerfectoid.Questions.Q35.RankTransfer
public import LocalPerfectoid.Questions.Q35.RankCompletion
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionEnd
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionSchwarz
public import LocalPerfectoid.Shared.MixedVanishing

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum UniformSpace Obstruction
open scoped LocalPerfectoid.ScottishBook.Obstruction.GluedDisc.Data
universe u

/-- Targets of arbitrary universe, with no completeness hypothesis on the target. -/
def NoStableReplacement : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
    (_ : IsTopologicalRing A) (_ : IsTateRing A) (_ : CompleteSpace A)
    (_ : T2Space A) (P : Pair A), IsUniform A ∧
    ∀ (B : Type u) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
      [IsTateRing B] [IsStablyUniform B] (Q : Pair B) (f : P.Hom Q),
      Function.Bijective f.spaComap → ResidueIsos f → False

end LocalPerfectoid.ScottishBook
end
