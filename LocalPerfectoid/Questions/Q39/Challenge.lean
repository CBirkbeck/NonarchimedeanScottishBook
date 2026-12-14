module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Problem 39: annihilation in a direct limit of finite modules

The target is an algebraic step towards the problem. For a directed system of
finite modules, a scalar kills the direct limit if and only if it kills the image
of each module at some later stage. It is not an answer to the problem, and the
comparison with the cohomology of `𝒪⁺` is not part of the statement.

## The problem as posed

Problem 39 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 15 March 2021 (wording lightly edited):

Let `A` be an affinoid algebra over a nonarchimedean field, and let `j` be a
positive integer. Suppose that for `i = 1, …, j` the group `Hⁱ(Spa(A, A⁺), 𝒪⁺)`
is killed by some topologically nilpotent unit of `A`. Can this condition be
described ring-theoretically in terms of `A`?

## What was known before

For `j = 1` the condition is equivalent to `A` being seminormal (Kedlaya's
comment); Hansen–Kedlaya, Theorem 10.3, prove this for reduced `A` in mixed
characteristic. In characteristic zero, Torti, Theorem 1.2, shows that normal
affinoids satisfy the condition for every `j`, extending Bartenwerfer's result
for smooth ones.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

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
