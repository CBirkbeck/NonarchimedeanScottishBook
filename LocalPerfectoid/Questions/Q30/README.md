# Problem 30 — A nonnoetherian analytic stalk on a strongly noetherian domain

[`ScottishBook.Question30.counterexample`](Solution.lean) answers the question negatively in every prime characteristic, including two. The example is a complete strongly noetherian Tate domain of Krull dimension one. The point has rank one and support zero. For every pair of definition, the original structure presheaf is a sheaf and its stalk at this point is a nonnoetherian local ring. The domain is nonuniform.

[UniformProjection.lean](UniformProjection.lean) identifies the uniformization with the ordinary annulus as a topological ring. The [ordinary endpoint stalk](OrdinaryStalk.lean) is a field. See [the comparison](../../../notes/Problem30Stalk.md#10-uniformization-and-the-ordinary-stalk). The uniform variant remains unresolved here.

## Proof

1. [Example.lean](Example.lean) constructs the graph on a two-endpoint Laurent completion. The derivatives give the obstruction on the actual stalk. [Point.lean](Point.lean) proves the support assertion.
2. [Difference.lean](Difference.lean) proves exactness at rational cuts by correcting Laurent terms. [ScalarField.lean](ScalarField.lean) constructs a common field of derivative constants for Banach open mapping. [Restricted.lean](Restricted.lean) lifts exactness to every finite number of Tate variables. [Endpoints.lean](Endpoints.lean) patches principal quotients using endpoint shifts.
3. [Noetherian.lean](Noetherian.lean) proves the base case by avoiding finitely many exceptional radii. [PieceNoeth.lean](PieceNoeth.lean) proves strong noetherianity on rational intervals crossing no threshold.
4. [Reduction.lean](Reduction.lean) normalizes all coefficients simultaneously near each irrational radius and applies [Weierstrass division](Distinguished.lean) to a multiple of the generator's $p$-th power. [Strong.lean](Strong.lean) completes the induction for Tau Ceti's restricted power series completions.
5. [Analytic.lean](Analytic.lean) proves the result for analytic affinoid adic spaces with any choice of ring of integral elements.
6. [OrdinaryDimension.lean](OrdinaryDimension.lean) and [Specialization.lean](Specialization.lean) compute the dimension of ordinary rational pieces. [Dimension.lean](Dimension.lean) proves that every quotient of the example by a nonzero ideal is Artinian and computes its Krull dimension.
7. [OuterChart.lean](OuterChart.lean) and [Outer.lean](Outer.lean) give both directions of the comparison on rational outer annuli. [Factor.lean](Factor.lean) provides a return map on each piece through a completed rational localization. [Model.lean](Model.lean) embeds the stalk into the square-free algebra over the endpoint field.
8. [Structure.lean](Structure.lean) computes the [local ring](../../../notes/Problem30Stalk.md#9-computing-the-stalk-in-lean). It has Krull dimension zero. Each element of the maximal ideal has zero $p$-th power, but every power of that ideal is nonzero. The cotangent space over the actual residue field has dimension $\aleph_0$.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question30.counterexample` proves the unconditional existence theorem.
- `ScottishBook.Question30.solution` retains the derivation criterion.

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [ThirtyConstruction.lean](ThirtyConstruction.lean)
- [Rational.lean](Rational.lean)
- [Dense.lean](Dense.lean)
- [Graph.lean](Graph.lean)
- [GraphRing.lean](GraphRing.lean)
- [GraphStalk.lean](GraphStalk.lean)
- [Ordinary.lean](Ordinary.lean)
- [Radii.lean](Radii.lean)
- [Annulus.lean](Annulus.lean)
- [Restriction.lean](Restriction.lean)
- [GaussField.lean](GaussField.lean)
- [Derivative.lean](Derivative.lean)
- [Correction.lean](Correction.lean)
- [Symbols.lean](Symbols.lean)
- [Principal.lean](Principal.lean)
- [Example.lean](Example.lean)
- [Point.lean](Point.lean)
- [Cut.lean](Cut.lean)
- [Glue.lean](Glue.lean)
- [Expansion.lean](Expansion.lean)
- [Local.lean](Local.lean)
- [Density.lean](Density.lean)
- [Lifts.lean](Lifts.lean)
- [Scalar.lean](Scalar.lean)
- [Overlap.lean](Overlap.lean)
- [Difference.lean](Difference.lean)
- [Generators.lean](Generators.lean)
- [OrdNoeth.lean](OrdNoeth.lean)
- [PieceNoeth.lean](PieceNoeth.lean)
- [Locus.lean](Locus.lean)
- [Separate.lean](Separate.lean)
- [Subdivision.lean](Subdivision.lean)
- [Noetherian.lean](Noetherian.lean)
- [ScalarField.lean](ScalarField.lean)
- [Restricted.lean](Restricted.lean)
- [Endpoints.lean](Endpoints.lean)
- [SeriesPrincipal.lean](SeriesPrincipal.lean)
- [Constants.lean](Constants.lean)
- [Packet.lean](Packet.lean)
- [Distinguished.lean](Distinguished.lean)
- [Reduction.lean](Reduction.lean)
- [Strong.lean](Strong.lean)
- [Analytic.lean](Analytic.lean)
- [OrdinaryDimension.lean](OrdinaryDimension.lean)
- [Specialization.lean](Specialization.lean)
- [Dimension.lean](Dimension.lean)
- [ThirtyNextChart.lean](ThirtyNextChart.lean)
- [ThirtyNextDifference.lean](ThirtyNextDifference.lean)
- [ThirtyDual.lean](ThirtyDual.lean)

This folder contains 3 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q30.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 30](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_30)
