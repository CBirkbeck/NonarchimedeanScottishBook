module

public import TauCeti.RingTheory.Huber.StronglyNoetherian
public import TauCeti.RingTheory.RegularLocalRing.Excellent

/-!
# Problem 37: excellence need not pass to a Tate algebra

The target negates the universal assertion that excellence of a complete,
Hausdorff, strongly noetherian Tate ring passes to its one-variable Tate algebra.
Every hypothesis and the conclusion of that assertion are written below.

`restrictedMvPowerSeriesCompletion 1 A` is Tau Ceti's completed restricted
power-series ring in one variable, with unit radius. `IsStronglyNoetherian`
requires the finite-variable Tate algebras to be noetherian; `IsExcellentRing`
is the algebraic excellence predicate on the underlying ring. It is not an
assumption about a noetherian ring of definition.

The stronger existing solution supplies a characteristic-two field with a
nonuniform Tate topology whose one-variable Tate algebra even fails the
G-ring condition. The challenge here retains the original universal question
rather than adding those extra properties to its target.
-/

@[expose] public section
noncomputable section
open TauCeti.Huber TauCeti.Excellence

namespace ScottishBook.Question37

/-- Excellence does not always pass from the given Tate ring to its Tate algebra. -/
def Statement : Prop :=
  ¬ (∀ (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [NonarchimedeanRing A] [T2Space A] [CompleteSpace A] [IsTateRing A]
      [IsStronglyNoetherian A], IsExcellentRing A →
    IsExcellentRing (restrictedMvPowerSeriesCompletion 1 A))

end ScottishBook.Question37
end
