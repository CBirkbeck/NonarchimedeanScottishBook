module

public import LocalPerfectoid.Questions.Q16.SixteenMainDefinitions

/-!
# Problem 16: challenge

This target is the proved topological kernel obstruction for every compact cover. It is not a theorem about diamonds; the reduction from diamonds remains outside the Lean result.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

universe u v
open Set Topology OnePoint ScottishSixteen

namespace ScottishBook.Question16

def Statement : Prop :=
  ∀ {V : Type u} [TopologicalSpace V] [CompactSpace V] (f : V → A)
      {Y : Type v} (q : X → Y)
      (hf : Continuous f) (hs : Function.Surjective f)
    (h : ∀ z, q (act z) = q z)
    [TopologicalSpace (Kernel f q)] [LocallyCompactSpace (Kernel f q)]
    (hd : Continuous (kernelDiagonal f q)) (hr : ∀ n, Continuous (kernelRow f q h n)),
    ∃ k : ℕ → ℕ, ¬ ∃ c : Kernel f q → Arrow k, Continuous c ∧
      ∀ x, endpoints (c x) = (f x.val.1, f x.val.2)

end ScottishBook.Question16
end
