module

public import TauCeti.RingTheory.Coherent.Basic

/-! # Chains of lattices at fixed finite accuracy

Both requirements concern submodules of the same finite module, all
containing a fixed nonzero scalar multiple of the first. This allows
passage to the completion of the valuation field by reduction modulo
the scalar.
-/

@[expose] public section
namespace ScottishFifteen

/-- Finiteness and solvability for descending chains bounded below by
a single nonzero scalar multiple of their first term. -/
def BoundedChains (V : Type) [CommRing V] : Prop :=
  ∀ {n : ℕ} (L : ℕ → Submodule V (Fin n → V)), Antitone L →
    (∀ i, (L i).FG) → ∀ d : V, d ≠ 0 → (∀ i, ∀ x ∈ L 0, d • x ∈ L i) →
    (⨅ i, L i).FG ∧
      ∀ a : ℕ → (Fin n → V), (∀ i j, i ≤ j → a j - a i ∈ L i) →
        ∃ x : Fin n → V, ∀ i, x - a i ∈ L i

end ScottishFifteen
