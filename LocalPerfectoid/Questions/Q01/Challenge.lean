module

public import LocalPerfectoid.Shared.FieldQuestions

/-!
# Problem 1: challenge

A uniform nonarchimedean Banach ring whose underlying ring is a field admits a complete multiplicative norm inducing its original topology.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

universe u

namespace ScottishBook.Question01

def Statement : Prop :=
  ScottishBookQuestions.Question1.{u}

end ScottishBook.Question01
end
