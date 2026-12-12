module

public import TauCeti.RingTheory.Huber.StronglyNoetherian
public import TauCeti.RingTheory.RegularLocalRing.Excellent

/-!
# Problem 37 stated independently of the counterexample

Source: https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_37
-/

@[expose] public section

open TauCeti.Huber TauCeti.Excellence

namespace ScottishBookQuestions

/-- Does excellence of a complete, strongly noetherian Tate ring pass
to the one-variable Tate algebra? -/
def Question37 : Prop :=
  ∀ (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [NonarchimedeanRing A] [T2Space A] [CompleteSpace A] [IsTateRing A]
      [IsStronglyNoetherian A], IsExcellentRing A →
    IsExcellentRing (restrictedMvPowerSeriesCompletion 1 A)

end ScottishBookQuestions
