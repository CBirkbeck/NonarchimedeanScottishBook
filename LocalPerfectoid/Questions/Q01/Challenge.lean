module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Problem 1: a multiplicative norm on a uniform Banach field

The given ring is complete and nonarchimedean, and its underlying ring is a
field. Uniformity is expressed here by the existence of a power-multiplicative
ring norm `M` inducing the given topology: `M (a^n) = (M a)^n` for positive `n`.

The claim is the existence of a *multiplicative* nonarchimedean norm `v`, with
`v 1 = 1`, the same topology, and completeness for its induced uniformity.
Every norm identity and both topology/completeness conditions are written below.
There is no chosen ground field and no finite-dimensionality hypothesis.

## The problem as posed

Problem 1 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 17 December 2015 (wording lightly edited):

Let `K` be a commutative nonarchimedean Banach ring whose underlying ring is a
field. Suppose `K` is uniform, i.e. its norm is equivalent to a
power-multiplicative norm. Is the topology on `K` defined by some multiplicative
norm?

## What was known before

Yes for Banach algebras over a nonarchimedean field that is not discretely
valued, so every perfectoid ring that is a field is a perfectoid field. The
answer is no without uniformity. Both are in Kedlaya's paper on Banach fields
(arXiv:1602.09004). Jiang's thesis (<https://escholarship.org/uc/item/0fq2m1vk>)
describes what a counterexample would look like and leaves its existence open.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
universe u

namespace ScottishBook.Question01

/-- The uniform Banach field assertion, with all hypotheses and norm identities explicit. -/
def Statement : Prop :=
  ∀ (A : Type u) [NormedCommRing A] [CompleteSpace A] [IsUltrametricDist A],
    IsField A →
    (∃ M : RingNorm A, (∀ a : A, ∀ n : ℕ, 0 < n → M (a ^ n) = M a ^ n) ∧
      (inferInstance : TopologicalSpace A) = M.toNormedRing.toUniformSpace.toTopologicalSpace) →
    ∃ v : RingNorm A, v 1 = 1 ∧ (∀ a b, v (a * b) = v a * v b) ∧
      (∀ a b, v (a + b) ≤ max (v a) (v b)) ∧
      (inferInstance : TopologicalSpace A) = v.toNormedRing.toUniformSpace.toTopologicalSpace ∧
      @CompleteSpace A v.toNormedRing.toUniformSpace

end ScottishBook.Question01
end
