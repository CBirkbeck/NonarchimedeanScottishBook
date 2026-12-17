# Problem 30 — A nonnoetherian analytic stalk on a strongly noetherian domain

[`ScottishBook.Question30.counterexample`](Solution.lean) answers the question negatively in every prime characteristic, including two. The example is a complete strongly noetherian Tate domain of Krull dimension one. The point has rank one and support zero. For every pair of definition, the original structure presheaf is a sheaf and its stalk at this point is a nonnoetherian local ring. The domain is nonuniform.

[UniformProjection.lean](UniformProjection.lean) identifies the uniformization with the ordinary annulus as a topological ring. The [ordinary endpoint stalk](OrdinaryStalk.lean) is a field. See [the comparison](../../../notes/Problem30Stalk.md#10-uniformization-and-the-ordinary-stalk).

The [uniform domain in characteristic two](UniformExample.lean) has a rank-one point with [height-one support](SupportX.lean). For every pair of definition both its original rational-section stalk and its associated sheaf stalk are nonnoetherian. [The proof of strong noetherianity](../../../notes/Problem30Uniform.md) for this same domain is for review. The proposed stalk calculation gives a one-dimensional domain with countably infinite cotangent dimension and a discrete valuation ring as normalization.

## Uniform construction

[Disc](Disc.lean) proves the Gauss norm is power multiplicative. [Along](Along.lean), [UniformWeights](UniformWeights.lean) and [UniformGraph](UniformGraph.lean) impose the horizontal equations. [Paired](Paired.lean) supplies the correction letters and verifies the square-zero identity. [UniformWitness](UniformWitness.lean) and [UniformStalk](UniformStalk.lean) construct the independent tangent directions. The [generic factor calculation](QuadraticFactor.lean), [shifted coordinates](Shifted.lean) and [ideal argument](Divisor.lean) treat the algebra of the proposed strong noetherianity proof. The verified analytic steps for this deformation are described below.

[Saturated](Saturated.lean) proves that principal ideals contract from the ambient ring. [Squares](Squares.lean) identifies the prime and adic spectra topologically with those of the ambient annulus times a disc. [AmbientDimension](AmbientDimension.lean) proves that the ordinary ring is noetherian and both rings have Krull dimension exactly two.

[RangeGlobal](RangeGlobal.lean) identifies the full interval chart with the uniform example. The [correction estimate](PairError.lean) controls the entire disc. [FreeInduction](FreeInduction.lean) removes free derivatives using the same sections as the stalk construction. [PairPatching](PairPatching.lean) proves density and exactness across each rational cut with any finite number of Tate variables. It patches a principal quotient from noetherian side quotients and a noetherian overlap.

[MonicChart](MonicChart.lean) proves injectivity of nonzero horizontal scalars modulo integral monic equations. The ordinary pieces, Weierstrass preparation for the constrained algebra and the analysis of generic primes still require work.

## Proof for the one-dimensional domain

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
- [Products.lean](Products.lean)
- [Cotangent.lean](Cotangent.lean)
- [Countable.lean](Countable.lean)
- [LocalEval.lean](LocalEval.lean)
- [Thick.lean](Thick.lean)
- [Linear.lean](Linear.lean)
- [Outer.lean](Outer.lean)
- [OuterKernel.lean](OuterKernel.lean)
- [Extend.lean](Extend.lean)
- [Factor.lean](Factor.lean)
- [OuterChart.lean](OuterChart.lean)
- [Model.lean](Model.lean)
- [Structure.lean](Structure.lean)
- [UniformProjection.lean](UniformProjection.lean)
- [OrdinaryStalk.lean](OrdinaryStalk.lean)
- [Along.lean](Along.lean)
- [Disc.lean](Disc.lean)
- [UniformWeights.lean](UniformWeights.lean)
- [UniformGraph.lean](UniformGraph.lean)
- [UniformWitness.lean](UniformWitness.lean)
- [UniformStalk.lean](UniformStalk.lean)
- [Paired.lean](Paired.lean)
- [SupportX.lean](SupportX.lean)
- [UniformExample.lean](UniformExample.lean)
- [Saturated.lean](Saturated.lean)
- [Squares.lean](Squares.lean)
- [QuadraticFactor.lean](QuadraticFactor.lean)
- [Shifted.lean](Shifted.lean)
- [Divisor.lean](Divisor.lean)
- [AmbientBound.lean](AmbientBound.lean)
- [AmbientCut.lean](AmbientCut.lean)
- [AmbientDimension.lean](AmbientDimension.lean)
- [AmbientOuter.lean](AmbientOuter.lean)
- [AmbientRational.lean](AmbientRational.lean)
- [FreeInduction.lean](FreeInduction.lean)
- [FreeOperator.lean](FreeOperator.lean)
- [FreeRoot.lean](FreeRoot.lean)
- [Monic.lean](Monic.lean)
- [MonicChart.lean](MonicChart.lean)
- [MonicFamily.lean](MonicFamily.lean)
- [MonicField.lean](MonicField.lean)
- [MonicMap.lean](MonicMap.lean)
- [MonicShift.lean](MonicShift.lean)
- [PairBounds.lean](PairBounds.lean)
- [PairChart.lean](PairChart.lean)
- [PairDensity.lean](PairDensity.lean)
- [PairDifference.lean](PairDifference.lean)
- [PairError.lean](PairError.lean)
- [PairEstimate.lean](PairEstimate.lean)
- [PairFactors.lean](PairFactors.lean)
- [PairGlobal.lean](PairGlobal.lean)
- [PairLifts.lean](PairLifts.lean)
- [PairOperators.lean](PairOperators.lean)
- [PairPatching.lean](PairPatching.lean)
- [PairResidue.lean](PairResidue.lean)
- [PairStep.lean](PairStep.lean)
- [PairSum.lean](PairSum.lean)
- [PairSurjection.lean](PairSurjection.lean)
- [RangeChart.lean](RangeChart.lean)
- [RangeCommute.lean](RangeCommute.lean)
- [RangeCut.lean](RangeCut.lean)
- [RangeEndpoint.lean](RangeEndpoint.lean)
- [RangeGlobal.lean](RangeGlobal.lean)
- [RangeLevel.lean](RangeLevel.lean)
- [RangePatch.lean](RangePatch.lean)
- [RangePrincipal.lean](RangePrincipal.lean)
- [RangeScalar.lean](RangeScalar.lean)
- [RangeTate.lean](RangeTate.lean)
- [RangeWeights.lean](RangeWeights.lean)

This folder contains 3 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q30.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 30](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_30)
