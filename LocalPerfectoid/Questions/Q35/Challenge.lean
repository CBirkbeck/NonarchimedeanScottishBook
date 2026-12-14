module

public import LocalPerfectoid.Questions.Q35.Problem35Definitions

/-!
# Problem 35: challenge

The target rules out a stably uniform replacement inducing a bijection on spectra together with the required compatible isomorphisms of completed residue fields.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

universe u
open LocalPerfectoid.ScottishBook

namespace ScottishBook.Question35

def Statement : Prop :=
  NoStableReplacement.{u}

end ScottishBook.Question35
end
