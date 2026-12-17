module
public import LocalPerfectoid.Questions.Q21.Clopen

/-! # Complementary Laurent inequalities on the closed fibre

The inverse on the exterior component is powerbounded. The original
coordinate is topologically nilpotent on the complementary component.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Clopen

open TauCeti TauCeti.Huber Filter Topology

def Dual {T : Type} [CommRing T] [TopologicalSpace T] (x : T) : Prop :=
  ∃ e y : T, IsIdempotentElem e ∧ IsPowerBounded e ∧ IsTopologicallyNilpotent (e * x) ∧
    y * x = 1 - e ∧ e * y = 0 ∧ IsPowerBounded y

end ScottishTwentyOne.Clopen
end
