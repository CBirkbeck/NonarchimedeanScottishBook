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
