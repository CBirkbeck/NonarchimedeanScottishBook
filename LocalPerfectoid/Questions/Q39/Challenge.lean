module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section
namespace ScottishBook.Question39
universe u v w

/-- The finite-module part of the refinement criterion. -/
def Statement : Prop :=
  ∀ {R : Type u} [CommRing R] {ι : Type v} [Preorder ι] [DecidableEq ι]
    [IsDirectedOrder ι] [Nonempty ι] {H : ι → Type w} [∀ i, AddCommGroup (H i)]
    [∀ i, Module R (H i)] [∀ i, Module.Finite R (H i)]
    (F : ∀ i j, i ≤ j → H i →ₗ[R] H j) [DirectedSystem H (F · · ·)] (a : R),
    (∀ x : Module.DirectLimit H F, a • x = 0) ↔
      ∀ i, ∃ j, ∃ hij : i ≤ j, ∀ x, a • F i j hij x = 0

end ScottishBook.Question39
