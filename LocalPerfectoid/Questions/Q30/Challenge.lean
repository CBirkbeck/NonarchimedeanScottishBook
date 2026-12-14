module

public import LocalPerfectoid.Questions.Q30.ThirtyDualDefinitions

/-!
# Problem 30: challenge

This target is a sufficient criterion for the actual analytic stalk to be nonnoetherian. The required strongly noetherian example and its derivation witnesses are not yet formalized.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

open ScottishThirty TauCeti TauCeti.ValuationSpectrum TauCeti.Huber Filter Topology

namespace ScottishBook.Question30

def Statement : Prop :=
  ∀ {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
      {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
      [IsTateRing A] {Ap : Subring A} [CompleteSpace K]
      (P : PairOfDefinition A) (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)
    (ρ : A →+* K) (hρ : Continuous ρ)
    (d : ℕ → A →+ K) (hc : ∀ i, Continuous (d i))
    (hd : ∀ i a b, d i (a*b) = ρ a * d i b + ρ b * d i a)
    (u : ℕ → A) (hu : ∀ i, ‖ρ (u i)‖ ≤ 1)
    (z h : ℕ → ℕ → A) (hh : ∀ i, Tendsto (h i) atTop (𝓝 0))
    (hz : ∀ i n, z i (n+1) - z i n = h i n * (u i)^n)
    (hlim : ∀ i, Tendsto (fun n => ρ (z i n)) atTop (𝓝 0))
    (hone : ∀ i n, d i (z i n) = 1)
    (hzero : ∀ i j, i < j → ∀ n, d j (z i n) = 0),
    ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P Ap).stalk
      (point hAp ρ hρ))

end ScottishBook.Question30
end
