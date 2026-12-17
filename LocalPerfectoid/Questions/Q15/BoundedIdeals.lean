module

public import LocalPerfectoid.Questions.Q15.Chains

/-! # Descending chains of ideals bounded below by a fixed multiple -/

@[expose] public section
namespace ScottishFifteen

/-- The one-dimensional ideal version of the bounded lattice condition. -/
def BoundedIdeals (V : Type) [CommRing V] : Prop :=
  ∀ (L : ℕ → Ideal V), Antitone L →
    (∀ i, (L i).FG) → ∀ d : V, d ≠ 0 → (∀ i, ∀ x ∈ L 0, d * x ∈ L i) →
    (⨅ i, L i).FG ∧
      ∀ a : ℕ → V, (∀ i j, i ≤ j → a j - a i ∈ L i) →
        ∃ x : V, ∀ i, x - a i ∈ L i

end ScottishFifteen
