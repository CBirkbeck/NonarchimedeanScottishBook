module

public import LocalPerfectoid.Questions.Q21.ResidueCriterionDefinitions
public import LocalPerfectoid.Shared.FibreStableResultsDefinitions

/-!
# Problem 21: challenge

Perfectoid residue fields alone do not suffice. The criterion below is for complete uniform Tate rings in characteristic p. The motivating finite étale tower case remains separate.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

universe u
open LocalPerfectoid.ScottishBook TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBook.Question21

def Counterexample : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → StableFieldExample.{u} p

def RootCriterion : Prop :=
  ∀ {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [IsTateRing A] (S : Pair A) (p : ℕ)
      [hp : Fact p.Prime] [CompleteSpace A] [T2Space A] [IsUniform A] [CharP A p]
      (hr : PerfectoidResidues S p) (π : A) (hπ : IsPseudoUniformizer π),
    IsPerfectoidTateRing p A ↔ SimultaneousRoots S p π

end ScottishBook.Question21
end
