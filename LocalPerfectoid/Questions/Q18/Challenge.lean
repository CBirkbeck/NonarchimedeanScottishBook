module

public import LocalPerfectoid.Questions.Q18.EighteenTowerDefinitions

/-!
# Problem 18: challenge

The target is an exact criterion for a spectral tower completion. Constructing the tower from a local system is in prose; no general geometric monodromy classification is asserted.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open ScottishEighteen TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter

namespace ScottishBook.Question18

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : ℕ → Type)
    [∀ i, NormedCommRing (A i)] [∀ i, IsTateRing (A i)] [∀ i, CompleteSpace (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    (hA : ∀ i, IsPowMul (‖·‖ : A i → ℝ))
    {B : Type} [NormedCommRing B] [IsTateRing B] [CompleteSpace B]
    {K : Type} [Field K] (f : K →+* B) (ι : ∀ i, A i →+* B)
    (hι : ∀ i, Isometry (ι i)) (hσ : ∀ i j h x, ι j (σ i j h x) = ι i x)
    (hd : Dense (⋃ i, Set.range (ι i))),
    IsPerfectoidTateRing p B ↔ TraceCriterion p A σ

end ScottishBook.Question18
end
